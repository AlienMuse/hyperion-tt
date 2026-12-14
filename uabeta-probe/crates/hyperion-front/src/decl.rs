//! Native declaration expander (D1-1). Untrusted.
//!
//! A declaration expands to three things: a `Σ` record type, a term of that
//! type when every field is supplied, and a list of named obligations. An
//! obligation is emitted as an opaque declaration and recorded in
//! `<package>.obligations.json`. The kernel checks every emitted term; nothing
//! here is trusted.

use super::{Elab, Sexp, nth};

/// One named obligation: the name, a textual type summary and its status.
#[derive(Clone, Debug)]
pub struct Obligation {
    /// The declaration that produced the obligation.
    pub declaration: String,
    /// The stable obligation name.
    pub name: String,
    /// The type as written in the declaration.
    pub ty: String,
    /// `open` or `proved`.
    pub status: &'static str,
}

/// The seven declaration classes and their fixed field skeletons.
fn fields_of(class: &str) -> Option<&'static [&'static str]> {
    Some(match class {
        "category" => &["carrier", "segal", "complete"],
        "topos" => &[
            "category",
            "site",
            "localization",
            "left-exact",
            "accessible",
        ],
        "geom" => &["inverse", "direct", "adjunction", "left-exact"],
        "geometry" => &["tests", "finite-limits", "idempotent", "admissible"],
        "structure" => &["functor", "left-exact", "covers"],
        "structured" => &["carrier", "structure"],
        "structured-map" => &["underlying", "natural", "cartesian"],
        "derived-affine" => &["algebra", "presentation"],
        "derived-scheme" => &["chart", "atlas"],
        _ => return None,
    })
}

/// Whether a form head names a declaration class.
pub(crate) fn is_class(head: &str) -> bool {
    fields_of(head).is_some()
}

/// Render a parsed form back to text, for the obligation summary.
pub(crate) fn render(sexp: &Sexp) -> String {
    match sexp {
        Sexp::Atom(atom) => atom.clone(),
        Sexp::List(items) => {
            let mut out = String::from("(");
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(' ');
                }
                out.push_str(&render(item));
            }
            out.push(')');
            out
        }
    }
}

struct Field {
    name: String,
    ty: Sexp,
    term: Option<Sexp>,
}

/// Expand one declaration form into definitions, an optional record term and
/// the named obligations.
pub(crate) fn expand(
    elab: &mut Elab,
    items: &[Sexp],
    decls: &mut Vec<(String, u32, u32)>,
) -> Result<Vec<Obligation>, String> {
    let class = elab.atom(&items[0], "a declaration class")?.to_owned();
    let skeleton = fields_of(&class).ok_or_else(|| format!("unknown declaration {class}"))?;
    let name = elab
        .atom(nth(items, 1, &class)?, "a declaration name")?
        .to_owned();
    if elab.globals.contains_key(&name) || elab.globals.contains_key(&format!("{name}-type")) {
        return Err(format!("declaration {name} already exists"));
    }

    let mut level: u32 = 0;
    let mut fields: Vec<Field> = Vec::new();
    let mut obligations: Vec<(String, Sexp)> = Vec::new();
    for item in &items[2..] {
        let parts = elab.list(item, "a declaration clause")?;
        let head = elab.atom(nth(parts, 0, "a clause")?, "a clause head")?;
        match head {
            "at" => level = elab.number(nth(parts, 1, "at")?, "a universe level")?,
            "field" => {
                let field = elab
                    .atom(nth(parts, 1, "field")?, "a field name")?
                    .to_owned();
                if !skeleton.contains(&field.as_str()) {
                    return Err(format!(
                        "{class} has no field {field}; expected one of {skeleton:?}"
                    ));
                }
                if fields.iter().any(|existing| existing.name == field) {
                    return Err(format!("duplicate field {field}"));
                }
                let ty = parts
                    .get(2)
                    .ok_or_else(|| format!("field {field} needs a type"))?
                    .clone();
                let term = parts.get(3).cloned();
                fields.push(Field {
                    name: field,
                    ty,
                    term,
                });
            }
            "obligation" => {
                let obligation = elab
                    .atom(nth(parts, 1, "obligation")?, "an obligation name")?
                    .to_owned();
                let ty = parts
                    .get(2)
                    .ok_or_else(|| format!("obligation {obligation} needs a type"))?
                    .clone();
                obligations.push((obligation, ty));
            }
            other => return Err(format!("unknown declaration clause {other}")),
        }
    }
    if fields.is_empty() {
        return Err(format!("declaration {name} has no fields"));
    }
    if !fields.iter().any(|field| field.name == skeleton[0])
        && skeleton[0] == "carrier"
        && class == "category"
    {
        return Err("a category needs a carrier field".to_owned());
    }

    // The `Σ` record, with every field's type in scope of the earlier fields.
    let mut types = Vec::with_capacity(fields.len());
    for index in 0..fields.len() {
        // Field `index` sees the earlier fields as ordinary binders.
        for earlier in &fields[..index] {
            elab.ord.push(earlier.name.clone());
        }
        let ty = elab.term(&fields[index].ty);
        for _ in 0..index {
            elab.ord.pop();
        }
        types.push(ty?);
    }
    let mut record = *types.last().expect("non-empty");
    for index in (0..fields.len() - 1).rev() {
        record = elab.intern(9, &[types[index], record]);
    }
    let universe = elab.intern(0, &[level]);
    let type_index = elab.base + decls.len() as u32;
    decls.push((format!("{name}-type"), universe, record));
    elab.globals.insert(format!("{name}-type"), type_index);

    // The record term, when every field is supplied.
    let mut open: Vec<Obligation> = Vec::new();
    if fields.iter().all(|field| field.term.is_some()) {
        let mut terms = Vec::with_capacity(fields.len());
        for field in &fields {
            // Field terms live in the outer context: the record term is
            // checked component by component by the kernel.
            let term = elab.term(field.term.as_ref().expect("checked"));
            terms.push(term?);
        }
        let mut value = *terms.last().expect("non-empty");
        for index in (0..fields.len() - 1).rev() {
            value = elab.intern(10, &[terms[index], value]);
        }
        // The declared type is a term: a reference to the record type global.
        let type_ref = elab.intern(5, &[type_index]);
        let index = elab.base + decls.len() as u32;
        decls.push((name.clone(), type_ref, value));
        elab.globals.insert(name.clone(), index);
    } else {
        for field in fields.iter().filter(|field| field.term.is_none()) {
            let obligation = format!("{name}_{}", field.name);
            // The field type may mention earlier fields; an obligation is a
            // top-level declaration, so it must be closed. Fields that depend
            // on earlier ones need an explicit `(obligation ...)` clause.
            let ty = elab.term(&field.ty)?;
            let index = elab.base + decls.len() as u32;
            decls.push((obligation.clone(), ty, u32::MAX));
            elab.globals.insert(obligation.clone(), index);
            open.push(Obligation {
                declaration: name.clone(),
                name: obligation,
                ty: render(&field.ty),
                status: "open",
            });
        }
    }
    for (obligation, ty) in obligations {
        let elaborated = elab.term(&ty)?;
        if decls.iter().any(|(existing, _, _)| *existing == obligation)
            || open.iter().any(|existing| existing.name == obligation)
        {
            return Err(format!("obligation {obligation} already exists"));
        }
        let index = elab.base + decls.len() as u32;
        decls.push((obligation.clone(), elaborated, u32::MAX));
        elab.globals.insert(obligation.clone(), index);
        open.push(Obligation {
            declaration: name.clone(),
            name: obligation,
            ty: render(&ty),
            status: "open",
        });
    }
    Ok(open)
}

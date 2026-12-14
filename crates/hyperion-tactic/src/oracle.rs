//! The kernel as the only judge of a candidate (LCF discipline).
//!
//! The oracle holds the snapshot of everything declared so far. A candidate
//! `t : T` in a context `Γ` is checked as the closed declaration
//! `(def probe (Π Γ. T) (λ Γ. t))` appended to that snapshot; the snapshot
//! itself is never changed by a probe, so the library is checked once and
//! each probe costs one declaration.

use std::collections::HashMap;

use hyperion_front::Sexp;
use hyperion_kernel::{Limits, Snapshot};

use crate::term::{Def, atom, form, list, show};

/// A hypothesis of a goal: a name bound by an ordinary binder.
#[derive(Clone, Debug)]
pub struct Hyp {
    pub name: String,
    pub ty: Sexp,
}

pub struct Oracle {
    snapshot: Snapshot,
    names: Vec<String>,
    limits: Limits,
    /// Surface types and bodies of the declarations the engine can read.
    pub defs: HashMap<String, Def>,
    /// Number of kernel probes so far.
    pub probes: u64,
}

impl Oracle {
    pub fn new(limits: Limits) -> Self {
        Self {
            snapshot: Snapshot::empty(),
            names: Vec::new(),
            limits,
            defs: HashMap::new(),
            probes: 0,
        }
    }

    pub fn snapshot(&self) -> &Snapshot {
        &self.snapshot
    }

    pub fn has_global(&self, name: &str) -> bool {
        self.names.iter().any(|known| known == name)
    }

    /// Check a top-level form and add it to the library.
    pub fn declare(&mut self, text: &str) -> Result<(), String> {
        let bytes = hyperion_front::compile_after(&self.names, text)?;
        let next = self
            .snapshot
            .append(&bytes, &self.limits)
            .map_err(|failure| failure.to_string())?;
        self.names = (0..next.len())
            .map(|index| next.name(index).unwrap_or_default().to_owned())
            .collect();
        self.snapshot = next;
        for form in hyperion_front::parse(text)? {
            record(&mut self.defs, &form);
        }
        Ok(())
    }

    /// Ask the kernel whether `term : ty` in `ctx`.
    pub fn check(&mut self, ctx: &[Hyp], ty: &Sexp, term: &Sexp) -> Result<(), String> {
        self.probes += 1;
        let mut closed_ty = ty.clone();
        let mut closed = term.clone();
        for hyp in ctx.iter().rev() {
            closed_ty = form(
                "pi",
                vec![list(vec![atom(&hyp.name), hyp.ty.clone()]), closed_ty],
            );
            closed = form("lam", vec![list(vec![atom(&hyp.name)]), closed]);
        }
        let probe = format!(
            "(def probe'{} {} {})",
            self.probes,
            show(&closed_ty),
            show(&closed)
        );
        let bytes = hyperion_front::compile_after(&self.names, &probe)?;
        self.snapshot
            .append(&bytes, &self.limits)
            .map(|_| ())
            .map_err(|failure| failure.to_string())
    }
}

/// Remember the surface type and body of a `def` or `axiom`.
fn record(defs: &mut HashMap<String, Def>, form: &Sexp) {
    let parts = crate::term::items(form);
    let (Some(head), Some(name)) = (
        parts.first().and_then(crate::term::as_atom),
        parts.get(1).and_then(crate::term::as_atom),
    ) else {
        return;
    };
    let Some(ty) = parts.get(2) else { return };
    match head {
        "def" => {
            defs.insert(
                name.to_owned(),
                Def {
                    ty: ty.clone(),
                    body: parts.get(3).cloned(),
                },
            );
        }
        "axiom" => {
            defs.insert(
                name.to_owned(),
                Def {
                    ty: ty.clone(),
                    body: None,
                },
            );
        }
        _ => {}
    }
}

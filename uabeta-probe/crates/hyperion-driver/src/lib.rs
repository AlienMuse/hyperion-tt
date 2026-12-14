//! Untrusted driver layer: declaration splitting, dependency DAGs, the
//! content-addressed cache, and deterministic parallel checking.
//!
//! Nothing here is trusted. Every judgement reported by this crate is the
//! kernel's own: the driver only decides *which* prefix of the source to hand
//! to `hyperion_front::compile` and `hyperion_kernel::replay`, and *how* to
//! merge the results. The kernel is unchanged and unaware of this crate.

use std::collections::HashMap;

use hyperion_kernel::{Limits, replay};

pub mod bench;
pub mod cache;
pub mod parallel;

pub use cache::{Cache, LimitsDigest, digest_of};
pub use parallel::{check_parallel, check_parallel_with, check_reference};

/// One top-level form of a source file.
#[derive(Clone, Debug)]
pub struct Form {
    /// The text of the form, comments stripped and whitespace normalised.
    pub text: String,
    /// The declared name, when the head is a declaration form.
    pub name: Option<String>,
}

/// The outcome of one declaration, as decided by the kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The declaration was accepted.
    Accepted,
    /// The declaration was rejected; the text is the kernel's failure.
    Rejected(String),
}

impl Verdict {
    pub fn is_accepted(&self) -> bool {
        matches!(self, Verdict::Accepted)
    }
}

/// The verdict for one declaration plus its normal form when accepted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclVerdict {
    pub index: usize,
    pub name: String,
    pub verdict: Verdict,
    /// Normal form text; empty when the declaration is opaque or rejected.
    pub normal: String,
}

/// A source split into forms with its dependency edges.
#[derive(Clone, Debug)]
pub struct Program {
    pub forms: Vec<Form>,
    /// `deps[i]` are the indices of earlier forms that `i` mentions.
    pub deps: Vec<Vec<usize>>,
}

/// Split a source into top-level forms.
///
/// Semicolon comments run to the end of the line. Parentheses nest; a form is
/// a balanced top-level list. Anything outside a list is ignored.
pub fn split(source: &str) -> Vec<Form> {
    let mut forms = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut in_comment = false;
    for (index, ch) in source.char_indices() {
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            continue;
        }
        match ch {
            ';' => in_comment = true,
            '(' => {
                if depth == 0 {
                    start = index;
                }
                depth += 1;
            }
            ')' => {
                if depth == 0 {
                    continue;
                }
                depth -= 1;
                if depth == 0 {
                    let text = normalise(&source[start..=index]);
                    let name = declared_name(&text);
                    forms.push(Form { text, name });
                }
            }
            _ => {}
        }
    }
    forms
}

/// Collapse whitespace runs to single spaces.
fn normalise(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut space = false;
    for ch in text.chars() {
        if ch.is_whitespace() {
            space = true;
            continue;
        }
        if space && !out.is_empty() {
            out.push(' ');
        }
        space = false;
        out.push(ch);
    }
    out
}

/// The leading atoms of a form, at most the first two.
fn leading_atoms(text: &str, want: usize) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut current = String::new();
    for ch in text.chars() {
        let delimiter = ch == '(' || ch == ')' || ch.is_whitespace();
        if delimiter {
            if !current.is_empty() {
                out.push(std::mem::take(&mut current));
                if out.len() == want {
                    break;
                }
            }
        } else {
            current.push(ch);
        }
    }
    if out.len() < want && !current.is_empty() {
        out.push(current);
    }
    out
}

/// The declared name of a form: the second atom for a declaration head.
fn declared_name(text: &str) -> Option<String> {
    let atoms = leading_atoms(text, 2);
    if atoms.len() == 2 && is_declaration_head(&atoms[0]) {
        Some(atoms[1].clone())
    } else {
        None
    }
}

fn is_declaration_head(head: &str) -> bool {
    matches!(
        head,
        "def"
            | "axiom"
            | "category"
            | "topos"
            | "geom"
            | "geometry"
            | "structure"
            | "structured"
            | "structured-map"
            | "derived-affine"
            | "derived-scheme"
    )
}

/// Atoms of a form, used for the (over-approximating) dependency scan.
fn atoms(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start: Option<usize> = None;
    for (index, ch) in text.char_indices() {
        let delimiter = ch == '(' || ch == ')' || ch.is_whitespace();
        if delimiter {
            if let Some(begin) = start.take() {
                out.push(&text[begin..index]);
            }
        } else if start.is_none() {
            start = Some(index);
        }
    }
    if let Some(begin) = start {
        out.push(&text[begin..]);
    }
    out
}

/// Split and compute the dependency edges.
///
/// The edges over-approximate: a form depends on every earlier declared name
/// it mentions, whether or not the mention is a reference. Over-approximating
/// only serialises more work; it cannot change a verdict.
pub fn program(source: &str) -> Program {
    let forms = split(source);
    let mut by_name: HashMap<&str, usize> = HashMap::new();
    for (index, form) in forms.iter().enumerate() {
        if let Some(name) = &form.name {
            by_name.insert(name.as_str(), index);
        }
    }
    let mut deps = Vec::with_capacity(forms.len());
    for (index, form) in forms.iter().enumerate() {
        let mut edges = Vec::new();
        for atom in atoms(&form.text) {
            if let Some(&other) = by_name.get(atom)
                && other < index
                && !edges.contains(&other)
            {
                edges.push(other);
            }
        }
        edges.sort_unstable();
        deps.push(edges);
    }
    Program { forms, deps }
}

impl Program {
    /// The transitive dependency closure of `index`, including itself, in
    /// declaration order.
    pub fn closure(&self, index: usize) -> Vec<usize> {
        let mut seen = vec![false; self.forms.len()];
        let mut stack = vec![index];
        while let Some(item) = stack.pop() {
            if seen[item] {
                continue;
            }
            seen[item] = true;
            for &dep in &self.deps[item] {
                stack.push(dep);
            }
        }
        (0..=index).filter(|i| seen[*i]).collect()
    }

    /// A source text for the given indices, in declaration order.
    pub fn source_for(&self, indices: &[usize]) -> String {
        let mut out = String::new();
        for &index in indices {
            out.push_str(&self.forms[index].text);
            out.push('\n');
        }
        out
    }
}

/// Check the whole program sequentially: one compile and one replay.
pub fn check_sequential(source: &str, limits: &Limits) -> Result<Vec<DeclVerdict>, String> {
    let bytes = hyperion_front::compile(source)?;
    let snapshot = replay(&bytes, limits).map_err(|failure| failure.to_string())?;
    let mut out = Vec::with_capacity(snapshot.len());
    for index in 0..snapshot.len() {
        let name = snapshot.name(index).unwrap_or("?").to_owned();
        out.push(DeclVerdict {
            index,
            name,
            verdict: Verdict::Accepted,
            normal: snapshot.normal(index).unwrap_or_default(),
        });
    }
    Ok(out)
}

/// Check one declaration together with its dependency closure in a fresh
/// arena. Only that declaration's verdict is reported.
pub fn check_one(program: &Program, index: usize, limits: &Limits) -> DeclVerdict {
    let name = program.forms[index]
        .name
        .clone()
        .unwrap_or_else(|| format!("form{index}"));
    let closure = program.closure(index);
    let source = program.source_for(&closure);
    let outcome = hyperion_front::compile(&source)
        .and_then(|bytes| replay(&bytes, limits).map_err(|failure| failure.to_string()));
    match outcome {
        Ok(snapshot) if !snapshot.is_empty() => {
            let last = snapshot.len() - 1;
            DeclVerdict {
                index,
                name,
                verdict: Verdict::Accepted,
                normal: snapshot.normal(last).unwrap_or_default(),
            }
        }
        Ok(_) => DeclVerdict {
            index,
            name,
            verdict: Verdict::Rejected("empty snapshot".to_owned()),
            normal: String::new(),
        },
        Err(failure) => DeclVerdict {
            index,
            name,
            verdict: Verdict::Rejected(failure),
            normal: String::new(),
        },
    }
}

//! Hyperion-TT tactic engine. Untrusted.
//!
//! A source file may state `(theorem name TYPE (by tactic …))`. [`expand`]
//! runs the tactics and replaces each theorem by an ordinary
//! `(def name TYPE term)`; the output is a plain source file, and the package
//! compiled from it is replayed by the kernel from an empty snapshot like any
//! other. Tactics and holes never reach the kernel (LCF discipline): every
//! candidate a tactic proposes is checked by `Snapshot::append` against the
//! library declared so far, and the finished term once more as a declaration.

#![forbid(unsafe_code)]

mod kan;
mod oracle;
mod tactic;
mod term;

use std::time::Instant;

use hyperion_kernel::Limits;

pub use oracle::{Hyp, Oracle};
pub use tactic::{Engine, Goal, State, Tactic};

/// One theorem proved by [`expand`].
#[derive(Clone, Debug)]
pub struct Proved {
    pub name: String,
    /// The proof term found, in surface syntax.
    pub term: String,
    /// Kernel probes spent on this theorem.
    pub probes: u64,
    pub micros: u128,
}

/// The expanded source and what was proved.
#[derive(Clone, Debug)]
pub struct Expansion {
    pub source: String,
    pub proved: Vec<Proved>,
}

/// Whether a source uses tactics at all.
pub fn has_tactics(source: &str) -> bool {
    hyperion_driver::split(source)
        .iter()
        .any(|form| form.text.starts_with("(theorem "))
}

/// Run every theorem's tactics; every other form is checked and kept.
pub fn expand(source: &str, limits: &Limits) -> Result<Expansion, String> {
    let mut oracle = Oracle::new(*limits);
    let mut out = Vec::new();
    let mut proved = Vec::new();
    for piece in hyperion_driver::split(source) {
        let forms = hyperion_front::parse(&piece.text)?;
        let Some(form) = forms.first() else { continue };
        if term::head(form) != Some("theorem") {
            oracle
                .declare(&piece.text)
                .map_err(|failure| match &piece.name {
                    Some(name) => format!("{name}: {failure}"),
                    None => failure,
                })?;
            out.push(piece.text);
            continue;
        }
        let parts = term::items(form);
        let (Some(name), Some(ty), Some(script)) = (
            parts.get(1).and_then(term::as_atom),
            parts.get(2),
            parts.get(3),
        ) else {
            return Err("theorem: expected (theorem name TYPE (by …))".to_owned());
        };
        if term::head(script) != Some("by") {
            return Err(format!("theorem {name}: the proof must be (by …)"));
        }
        let steps = term::items(script)[1..]
            .iter()
            .map(Tactic::parse)
            .collect::<Result<Vec<_>, _>>()
            .map_err(|failure| format!("theorem {name}: {failure}"))?;
        let started = Instant::now();
        let before = oracle.probes;
        let mut engine = Engine::new(&mut oracle);
        let state = engine
            .run(&Tactic::Seq(steps), State::new(ty.clone()))
            .map_err(|failure| format!("theorem {name}: {failure}"))?;
        let Some(found) = state.term() else {
            return Err(format!(
                "theorem {name}: {} goal(s) left\n{}",
                state.goals.len(),
                state.describe()
            ));
        };
        let def = format!("(def {name} {} {})", term::show(ty), term::show(&found));
        oracle.declare(&def).map_err(|failure| {
            format!("theorem {name}: the finished term was rejected: {failure}")
        })?;
        proved.push(Proved {
            name: name.to_owned(),
            term: term::show(&found),
            probes: oracle.probes - before,
            micros: started.elapsed().as_micros(),
        });
        out.push(def);
    }
    let mut source = out.join("\n");
    source.push('\n');
    Ok(Expansion { source, proved })
}

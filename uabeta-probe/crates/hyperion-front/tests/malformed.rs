//! Malformed input never panics: the elaborator and the kernel answer every
//! source text with `Ok` or `Err` (DESIGN §9.1 rule 1, FE.1).

use std::panic::{AssertUnwindSafe, catch_unwind};

use hyperion_front::compile;
use hyperion_kernel::{Limits, replay};

/// Every keyword the surface language dispatches on.
const HEADS: &[&str] = &[
    "U",
    "pi",
    "sigma",
    "lam",
    "app",
    "pair",
    "fst",
    "snd",
    "suc",
    "ann",
    "bool-elim",
    "nat-elim",
    "path",
    "plam",
    "papp",
    "two-elim",
    "le",
    "empty-elim",
    "hom",
    "hom-lam",
    "hom-app",
    "vertex",
    "ext",
    "ext-lam",
    "srec-or",
    "rec-or",
    "ext-app",
    "text",
    "text-lam",
    "text-app",
    "system",
    "glue-type",
    "glue",
    "unglue",
    "equiv",
    "transp",
    "hcomp",
    "fill",
    "con",
    "hit-elim",
    "htrans",
    "comp",
    "dand",
    "dor",
    "dnot",
    "tope-le",
    "tope-and",
    "tope-or",
    "tope-top",
    "tope-bot",
    "eq",
    "and",
    "or",
    "not",
    "top",
    "bot",
    "wall",
    "def",
    "axiom",
    "data",
    "theorem",
    "category",
    "topos",
    "structure",
    "derived-scheme",
    "at",
    "field",
    "obligation",
];

/// Operands that reach every parser position: atoms, binders, walls, faces.
const LEAVES: &[&str] = &[
    "x",
    "i",
    "Bool",
    "true",
    "zero",
    "0",
    "1",
    "d0",
    "d1",
    "[]",
    "()",
    "(i)",
    "(x Bool)",
    "(top)",
    "(eq i 1)",
    "(U 0)",
    "(wall (top) true [])",
];

/// Places a fragment in each syntactic position: top level, term, face, wall, tope, binder.
const PLACES: &[&str] = &[
    "#",
    "(def t Bool #)",
    "(def t (pi (x Bool) Bool) (lam (x) #))",
    "(def t Bool (comp (i) Bool true (wall # true [])))",
    "(def t Bool (comp (i) Bool true #))",
    "(def t (path (i) Bool true true) (plam (i) (dand i #)))",
    "(def t (U 1) (ext (i) # Bool []))",
    "(def t (U 1) (text (i j) (tope-and # (tope-le i j)) Bool []))",
    "(category c #)",
    "(category c (field #))",
];

fn survives(text: &str) -> Result<(), String> {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        if let Ok(bytes) = compile(text) {
            let _ = replay(&bytes, &Limits::default());
        }
    }));
    outcome.map_err(|_| format!("panicked on: {text}"))
}

/// Run on a large stack, as RS.5 asks of every caller of the checker.
fn on_big_stack(job: impl FnOnce() -> Vec<String> + Send + 'static) -> Vec<String> {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(|| {
            let failures = job();
            // Restore the default hook so that the assertion below reports.
            let _ = std::panic::take_hook();
            failures
        })
        .expect("thread")
        .join()
        .expect("join")
}

fn silence_panics() {
    std::panic::set_hook(Box::new(|_| {}));
}

#[test]
fn every_keyword_with_every_short_operand_list_is_answered() {
    let failures = on_big_stack(|| {
        silence_panics();
        let mut failures = Vec::new();
        for head in HEADS {
            for count in 0..=6 {
                for leaf in LEAVES {
                    let operands = vec![*leaf; count].join(" ");
                    let fragment = format!("({head} {operands})");
                    for place in PLACES {
                        if let Err(message) = survives(&place.replace('#', &fragment)) {
                            failures.push(message);
                        }
                    }
                }
            }
        }
        failures
    });
    assert!(
        failures.is_empty(),
        "{} panics, first: {:?}",
        failures.len(),
        failures.first()
    );
}

#[test]
fn random_forms_are_answered() {
    let failures = on_big_stack(|| {
        silence_panics();
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = move |bound: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % bound as u64) as usize
        };
        fn form(next: &mut impl FnMut(usize) -> usize, depth: u32) -> String {
            if depth == 0 || next(3) == 0 {
                return LEAVES[next(LEAVES.len())].to_owned();
            }
            let mut out = format!("({}", HEADS[next(HEADS.len())]);
            for _ in 0..next(6) {
                out.push(' ');
                out.push_str(&form(next, depth - 1));
            }
            out.push(')');
            out
        }
        let mut failures = Vec::new();
        for _ in 0..4_000 {
            let fragment = form(&mut next, 4);
            let place = PLACES[next(PLACES.len())];
            if let Err(message) = survives(&place.replace('#', &fragment)) {
                failures.push(message);
            }
        }
        failures
    });
    assert!(
        failures.is_empty(),
        "{} panics, first: {:?}",
        failures.len(),
        failures.first()
    );
}

#[test]
fn deep_nesting_and_stray_bytes_are_errors() {
    let failures = on_big_stack(|| {
        silence_panics();
        let mut failures = Vec::new();
        let deep = format!(
            "(def t Bool {}true{})",
            "(fst ".repeat(10_000),
            ")".repeat(10_000)
        );
        let texts = [
            deep,
            "(".repeat(100_000),
            ")".repeat(10),
            "(def".to_owned(),
            "(def t)".to_owned(),
            "(axiom)".to_owned(),
            "(data)".to_owned(),
            "(category)".to_owned(),
            "(category c ())".to_owned(),
            "\u{0}\u{1}\u{ff} ;".to_owned(),
            "()".to_owned(),
        ];
        for text in &texts {
            if let Err(message) = survives(text) {
                failures.push(message.chars().take(80).collect());
            }
        }
        // The deepest library source nests 30 lists; that depth still compiles.
        let deep_ok = format!("(def t Nat {}zero{})", "(suc ".repeat(30), ")".repeat(30));
        assert!(compile(&deep_ok).is_ok());
        assert!(
            compile(&"(".repeat(300))
                .unwrap_err()
                .contains("nested deeper")
        );
        failures
    });
    assert!(failures.is_empty(), "{failures:?}");
}

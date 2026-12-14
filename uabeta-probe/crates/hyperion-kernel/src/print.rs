//! Untrusted display of terms. Not part of the trusted base.
//!
//! This module only formats already-checked terms for diagnostics; it never
//! participates in acceptance.

use crate::arena::{Arena, Tag, TermId};

/// Pretty-print a term with de Bruijn indices. Diagnostics only.
pub(crate) fn pretty(arena: &Arena, id: TermId) -> String {
    let node = arena.node(id);
    match node.tag {
        Tag::Univ => format!("U{}", node.a),
        Tag::Data => format!("(data U{} {})", node.a, pretty(arena, node.b)),
        Tag::Ctor => format!(
            "(ctor {} {} {})",
            pretty(arena, node.a),
            node.b,
            pretty(arena, node.c)
        ),
        Tag::Con => format!(
            "(con g{} {} {} {})",
            node.a,
            node.b,
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::HitElim => format!(
            "(hit-elim {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::HTrans => format!(
            "(htrans {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::HParam => format!(
            "(hparam {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            node.c
        ),
        Tag::FSplit => format!(
            "(fsplit {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::Bool => "Bool".to_owned(),
        Tag::True => "true".to_owned(),
        Tag::False => "false".to_owned(),
        Tag::Var => format!("#{}", node.a),
        Tag::Global => format!("g{}", node.a),
        Tag::Pi => format!("(Π {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::Lam => format!("(λ {})", pretty(arena, node.a)),
        Tag::App => format!("({} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::Sigma => format!("(Σ {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::Pair => format!("⟨{}, {}⟩", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::Fst => format!("(fst {})", pretty(arena, node.a)),
        Tag::Snd => format!("(snd {})", pretty(arena, node.a)),
        Tag::Nat => "Nat".to_owned(),
        Tag::Zero => "zero".to_owned(),
        Tag::Suc => format!("(suc {})", pretty(arena, node.a)),
        Tag::BoolElim => format!(
            "(bool-elim {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::NatElim => format!(
            "(nat-elim {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::Ann => format!(
            "(ann {} : {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::D0 => "0".to_owned(),
        Tag::D1 => "1".to_owned(),
        Tag::DVar => format!("#d{}", node.a),
        Tag::DAnd => format!("(∧ {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::DOr => format!("(∨ {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::DNot => format!("(¬ {})", pretty(arena, node.a)),
        Tag::PathP => format!(
            "(PathP {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::PathLam => format!("(λdim {})", pretty(arena, node.a)),
        Tag::PathApp => format!(
            "(path-app {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::FaceTop => "⊤".to_owned(),
        Tag::FaceBot => "⊥".to_owned(),
        Tag::FaceEq => format!("(#d{}={})", node.a, node.b),
        Tag::FaceAnd => format!("({}∧{})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::FaceOr => format!("({}∨{})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::FaceNot => format!("(¬{})", pretty(arena, node.a)),
        Tag::Comp => format!(
            "(comp {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::WallsEmpty => "[]".to_owned(),
        Tag::Wall => format!(
            "(wall {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::Glue => format!(
            "(glue-type {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::GlueElem => format!(
            "(glue {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::Unglue => format!("(unglue {})", pretty(arena, node.a)),
        Tag::Two => "2".to_owned(),
        Tag::Two0 => "0₂".to_owned(),
        Tag::Two1 => "1₂".to_owned(),
        Tag::TwoElim => format!(
            "(two-elim {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::Le => format!("(≤ {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::Empty => "⊥".to_owned(),
        Tag::EmptyElim => format!(
            "(⊥-elim {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::Hom => format!(
            "(hom {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c)
        ),
        Tag::HomLam => format!("(hom-lam {})", pretty(arena, node.a)),
        Tag::HomApp => format!(
            "(hom-app {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::Vertex => format!("(vertex {})", pretty(arena, node.a)),
        Tag::Ext => format!(
            "(ext {} {} {} {})",
            node.a,
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::ExtLam => format!("(ext-lam {} {})", node.a, pretty(arena, node.b)),
        Tag::ExtApp => format!(
            "(ext-app {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::DimsNil => "[]".to_owned(),
        Tag::DimsCons => format!("(dims {} {})", pretty(arena, node.a), pretty(arena, node.b)),
        Tag::TopeLe => format!(
            "(tope-le {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::TopeTop => "⊤ᵈ".to_owned(),
        Tag::TopeBot => "⊥ᵈ".to_owned(),
        Tag::TopeAnd => format!(
            "(tope-and {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::TopeOr => format!(
            "(tope-or {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::SRecOr => format!(
            "(srec-or {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::RecOr => format!(
            "(rec-or {} {} {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::TExt => format!(
            "(text {} {} {} {})",
            node.a,
            pretty(arena, node.b),
            pretty(arena, node.c),
            pretty(arena, node.d)
        ),
        Tag::TExtLam => format!("(text-lam {} {})", node.a, pretty(arena, node.b)),
        Tag::TExtApp => format!(
            "(text-app {} {})",
            pretty(arena, node.a),
            pretty(arena, node.b)
        ),
        Tag::TermsNil => "[]".to_owned(),
        Tag::TermsCons => format!("(cons {} {})", pretty(arena, node.a), pretty(arena, node.b)),
    }
}

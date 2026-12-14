//! Dimension terms and face formulas.
//!
//! Dimension terms form a free De Morgan algebra: `i ∧ ¬i` is *not* zero.
//! Face formulas are cofibrations: `(i = 0) ∧ (i = 1)` *is* bottom. The two
//! algebras are represented separately on purpose.

use crate::core::{Failure, Kind};

/// A canonical set of bits with a single-word fast path.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub enum Bits {
    #[default]
    Empty,
    One(u64),
    Many(Vec<u64>),
}

impl Bits {
    fn from_words(mut words: Vec<u64>) -> Self {
        while words.last() == Some(&0) {
            words.pop();
        }
        match words.len() {
            0 => Bits::Empty,
            1 => Bits::One(words[0]),
            _ => Bits::Many(words),
        }
    }

    fn word(&self, index: usize) -> u64 {
        match self {
            Bits::Empty => 0,
            Bits::One(word) => {
                if index == 0 {
                    *word
                } else {
                    0
                }
            }
            Bits::Many(words) => words.get(index).copied().unwrap_or(0),
        }
    }

    fn len_words(&self) -> usize {
        match self {
            Bits::Empty => 0,
            Bits::One(_) => 1,
            Bits::Many(words) => words.len(),
        }
    }

    fn set(&mut self, index: usize) {
        let word = index / 64;
        let bit = 1u64 << (index % 64);
        match self {
            Bits::Empty => {
                if word == 0 {
                    *self = Bits::One(bit);
                } else {
                    let mut words = vec![0u64; word + 1];
                    words[word] = bit;
                    *self = Bits::Many(words);
                }
            }
            Bits::One(existing) => {
                if word == 0 {
                    *existing |= bit;
                } else {
                    let mut words = vec![0u64; word + 1];
                    words[0] = *existing;
                    words[word] = bit;
                    *self = Bits::Many(words);
                }
            }
            Bits::Many(words) => {
                if words.len() <= word {
                    words.resize(word + 1, 0);
                }
                words[word] |= bit;
            }
        }
    }

    fn clear(&mut self, index: usize) {
        let word = index / 64;
        let bit = 1u64 << (index % 64);
        match self {
            Bits::Empty => {}
            Bits::One(existing) => {
                if word == 0 {
                    *existing &= !bit;
                    if *existing == 0 {
                        *self = Bits::Empty;
                    }
                }
            }
            Bits::Many(words) => {
                if let Some(word) = words.get_mut(word) {
                    *word &= !bit;
                    if words.iter().all(|word| *word == 0) {
                        *self = Bits::Empty;
                    }
                }
            }
        }
    }

    fn contains(&self, index: usize) -> bool {
        self.word(index / 64) & (1u64 << (index % 64)) != 0
    }

    fn is_empty(&self) -> bool {
        match self {
            Bits::Empty => true,
            Bits::One(word) => *word == 0,
            Bits::Many(words) => words.iter().all(|word| *word == 0),
        }
    }

    fn subset(&self, other: &Bits) -> bool {
        (0..self.len_words()).all(|k| self.word(k) & !other.word(k) == 0)
    }

    fn intersects(&self, other: &Bits) -> bool {
        (0..self.len_words()).any(|k| self.word(k) & other.word(k) != 0)
    }

    fn union(&self, other: &Bits) -> Bits {
        let len = self.len_words().max(other.len_words());
        let mut words = vec![0u64; len];
        for (k, word) in words.iter_mut().enumerate() {
            *word = self.word(k) | other.word(k);
        }
        Bits::from_words(words)
    }

    fn to_words(&self) -> Vec<u64> {
        (0..self.len_words()).map(|k| self.word(k)).collect()
    }

    fn literals(&self) -> impl Iterator<Item = usize> + '_ {
        let words = self.to_words();
        words.into_iter().enumerate().flat_map(|(k, word)| {
            (0..64).filter_map(move |bit| {
                if word & (1u64 << bit) != 0 {
                    Some(k * 64 + bit)
                } else {
                    None
                }
            })
        })
    }
}

fn single(index: usize) -> Bits {
    let mut bits = Bits::Empty;
    bits.set(index);
    bits
}

/// A conjunction of dimension literals.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Lit {
    pos: Bits,
    neg: Bits,
}

impl Lit {
    fn literal(index: usize, positive: bool) -> Self {
        let mut lit = Lit::default();
        if positive {
            lit.pos = single(index);
        } else {
            lit.neg = single(index);
        }
        lit
    }

    fn subsumes(&self, other: &Lit) -> bool {
        self.pos.subset(&other.pos) && self.neg.subset(&other.neg)
    }

    fn key(&self) -> (Vec<u64>, Vec<u64>) {
        (self.pos.to_words(), self.neg.to_words())
    }
}

/// A dimension term in canonical disjunctive normal form.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Dim {
    clauses: Vec<Lit>,
}

impl Dim {
    pub fn zero() -> Self {
        Self {
            clauses: Vec::new(),
        }
    }

    pub fn one() -> Self {
        Self {
            clauses: vec![Lit::default()],
        }
    }

    /// The least `n` with every variable of this term below `n`.
    ///
    /// A closure can capture a dimension whose level exceeds the number of
    /// dimension entries in its environment, so the entry count alone is not
    /// a sound bound for the face solver (CV.14).
    pub fn level_bound(&self) -> usize {
        self.clauses
            .iter()
            .map(|clause| {
                let pos = clause.pos.literals().map(|bit| bit + 1).max().unwrap_or(0);
                let neg = clause.neg.literals().map(|bit| bit + 1).max().unwrap_or(0);
                pos.max(neg)
            })
            .max()
            .unwrap_or(0)
    }

    pub fn var(index: usize) -> Self {
        Self {
            clauses: vec![Lit::literal(index, true)],
        }
    }

    pub fn neg_var(index: usize) -> Self {
        Self {
            clauses: vec![Lit::literal(index, false)],
        }
    }

    fn single_lit(lit: Lit) -> Self {
        Self {
            clauses: Self::normalize(vec![lit]),
        }
    }

    fn normalize(mut clauses: Vec<Lit>) -> Vec<Lit> {
        clauses.sort_by_cached_key(|a| a.key());
        clauses.dedup();
        let mut out: Vec<Lit> = Vec::new();
        for clause in clauses {
            if out.iter().any(|old| old.subsumes(&clause)) {
                continue;
            }
            out.retain(|old| !clause.subsumes(old));
            out.push(clause);
        }
        out
    }

    pub fn meet(&self, other: &Dim) -> Dim {
        let mut clauses = Vec::new();
        for left in &self.clauses {
            for right in &other.clauses {
                clauses.push(Lit {
                    pos: left.pos.union(&right.pos),
                    neg: left.neg.union(&right.neg),
                });
            }
        }
        Self {
            clauses: Self::normalize(clauses),
        }
    }

    pub fn join(&self, other: &Dim) -> Dim {
        let mut clauses = self.clauses.clone();
        clauses.extend(other.clauses.iter().cloned());
        Self {
            clauses: Self::normalize(clauses),
        }
    }

    pub fn neg(&self) -> Dim {
        let mut out = Dim::one();
        for clause in &self.clauses {
            let mut negated = Dim::zero();
            for index in clause.pos.literals() {
                negated = negated.join(&Dim::single_lit(Lit::literal(index, false)));
            }
            for index in clause.neg.literals() {
                negated = negated.join(&Dim::single_lit(Lit::literal(index, true)));
            }
            out = out.meet(&negated);
        }
        out
    }

    /// Substitute `index := 1` when `end` is true, otherwise `index := 0`.
    pub fn subst(&self, index: usize, end: bool) -> Dim {
        let mut clauses = Vec::new();
        for clause in &self.clauses {
            let pos_hit = clause.pos.contains(index);
            let neg_hit = clause.neg.contains(index);
            if pos_hit && !end {
                continue;
            }
            if neg_hit && end {
                continue;
            }
            let mut new = clause.clone();
            if pos_hit {
                new.pos.clear(index);
            }
            if neg_hit {
                new.neg.clear(index);
            }
            clauses.push(new);
        }
        Self {
            clauses: Self::normalize(clauses),
        }
    }

    /// Literals of the canonical DNF, one list per clause. Used by read-back.
    pub(crate) fn literal_clauses(&self) -> Vec<Vec<(usize, bool)>> {
        self.clauses
            .iter()
            .map(|clause| {
                let mut literals: Vec<(usize, bool)> = clause
                    .pos
                    .literals()
                    .map(|index| (index, true))
                    .chain(clause.neg.literals().map(|index| (index, false)))
                    .collect();
                literals.sort_unstable();
                literals
            })
            .collect()
    }

    pub fn is_zero(&self) -> bool {
        self.clauses.is_empty()
    }

    /// If the term is a single positive dimension variable, return it.
    pub(crate) fn as_var(&self) -> Option<usize> {
        if self.clauses.len() != 1 {
            return None;
        }
        let clause = &self.clauses[0];
        if !clause.neg.is_empty() {
            return None;
        }
        let mut literals = clause.pos.literals();
        let variable = literals.next()?;
        if literals.next().is_some() {
            return None;
        }
        Some(variable)
    }

    pub fn is_one(&self) -> bool {
        self.clauses.len() == 1 && self.clauses[0].pos.is_empty() && self.clauses[0].neg.is_empty()
    }

    /// Substitute an arbitrary dimension term for a variable.
    pub fn substitute(&self, index: usize, target: &Dim) -> Dim {
        let mut out = Dim::zero();
        for clause in &self.clauses {
            let mut part = Dim::one();
            for variable in clause.pos.literals() {
                let factor = if variable == index {
                    target.clone()
                } else {
                    Dim::var(variable)
                };
                part = part.meet(&factor);
            }
            for variable in clause.neg.literals() {
                let factor = if variable == index {
                    target.neg()
                } else {
                    Dim::neg_var(variable)
                };
                part = part.meet(&factor);
            }
            out = out.join(&part);
        }
        out
    }

    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }
}

/// A face formula, used as cofibration.
#[derive(Clone, Debug)]
pub enum Formula {
    Top,
    Bottom,
    /// Variable index and endpoint; `true` is `1`.
    Endpoint(usize, bool),
    /// Order atom `a <= b` in the directed layer.
    Le(usize, usize),
    And(Box<Formula>, Box<Formula>),
    Or(Box<Formula>, Box<Formula>),
    Not(Box<Formula>),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Edge(pub usize, pub usize);

#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Cube {
    zeros: Bits,
    ones: Bits,
}

impl Cube {
    fn set(&mut self, index: usize, end: bool) {
        if end {
            self.ones.set(index);
        } else {
            self.zeros.set(index);
        }
    }

    fn contains(&self, index: usize) -> bool {
        self.zeros.contains(index) || self.ones.contains(index)
    }

    /// `self` (a source cube) implies `target` when it constrains at least as
    /// much as `target`.
    fn implies(&self, target: &Cube) -> bool {
        target.zeros.subset(&self.zeros) && target.ones.subset(&self.ones)
    }

    fn literals(&self) -> Vec<(usize, bool)> {
        let mut out: Vec<(usize, bool)> = self
            .zeros
            .literals()
            .map(|index| (index, false))
            .chain(self.ones.literals().map(|index| (index, true)))
            .collect();
        out.sort_unstable();
        out
    }

    fn merge(&self, other: &Cube) -> Option<Cube> {
        let zeros = self.zeros.union(&other.zeros);
        let ones = self.ones.union(&other.ones);
        if zeros.intersects(&ones) {
            None
        } else {
            Some(Cube { zeros, ones })
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
struct Branch {
    cube: Cube,
    order: Vec<Edge>,
}

impl Branch {
    fn implies(&self, other: &Branch) -> bool {
        self.cube.implies(&other.cube)
            && other
                .order
                .iter()
                .all(|edge| self.order.binary_search(edge).is_ok())
    }

    fn key(&self) -> (Vec<u64>, Vec<u64>, Vec<(usize, usize)>) {
        let order = self.order.iter().map(|edge| (edge.0, edge.1)).collect();
        (self.cube.zeros.to_words(), self.cube.ones.to_words(), order)
    }
}

/// A compiled face in canonical disjunctive normal form.
#[derive(Clone, Debug)]
pub struct Face {
    cube_vars: usize,
    order_vars: usize,
    branches: Vec<Branch>,
}

/// FC.11: a face *is* its canonical branch set.
///
/// `cube_vars` and `order_vars` record how wide the context was where the face
/// was compiled, which is bookkeeping for substitution bounds, not part of the
/// cofibration. Deriving equality compared them too, so the same cofibration
/// written under a wider context — a glue face inside a square against the same
/// face on its boundary line — came out unequal and the boundary check failed.
/// Branch lists are sorted and deduplicated by key, so comparing them alone is
/// canonical, and variable indices are levels, which already agree whenever two
/// faces are compared at all.
impl PartialEq for Face {
    fn eq(&self, other: &Self) -> bool {
        self.branches == other.branches
    }
}

impl Face {
    pub fn cube_vars(&self) -> usize {
        self.cube_vars
    }

    pub fn order_vars(&self) -> usize {
        self.order_vars
    }

    pub fn branches(&self) -> usize {
        self.branches.len()
    }

    pub fn is_bottom(&self) -> bool {
        self.branches.is_empty()
    }

    pub fn is_top(&self) -> bool {
        self.branches.len() == 1
            && self.branches[0].order.is_empty()
            && self.branches[0].cube.zeros.is_empty()
            && self.branches[0].cube.ones.is_empty()
    }

    /// Recover a positive cube formula (no order atoms). Used by read-back.
    pub(crate) fn to_formula(&self) -> Option<Formula> {
        if self.order_vars != 0 {
            return None;
        }
        if self.branches.is_empty() {
            return Some(Formula::Bottom);
        }
        let mut disjunction: Option<Formula> = None;
        for branch in &self.branches {
            if !branch.order.is_empty() {
                return None;
            }
            let mut conjunction: Option<Formula> = None;
            for (level, end) in branch.cube.literals() {
                let atom = Formula::Endpoint(level, end);
                conjunction = Some(match conjunction {
                    None => atom,
                    Some(previous) => Formula::And(Box::new(previous), Box::new(atom)),
                });
            }
            let branch = conjunction.unwrap_or(Formula::Top);
            disjunction = Some(match disjunction {
                None => branch,
                Some(previous) => Formula::Or(Box::new(previous), Box::new(branch)),
            });
        }
        Some(disjunction.unwrap_or(Formula::Top))
    }

    /// Whether the face mentions directed order atoms.
    pub fn has_order(&self) -> bool {
        self.order_vars != 0 || self.branches.iter().any(|branch| !branch.order.is_empty())
    }

    /// The single endpoint constraint of the face, if it is exactly `i = end`.
    pub(crate) fn as_endpoint(&self) -> Option<(usize, bool)> {
        if self.branches.len() != 1 {
            return None;
        }
        let branch = &self.branches[0];
        if !branch.order.is_empty() {
            return None;
        }
        let literals = branch.cube.literals();
        if literals.len() != 1 {
            return None;
        }
        Some(literals[0])
    }

    /// The cube assignments of every branch, in disjunctive normal form.
    ///
    /// Order atoms are ignored: callers that need them must reject order
    /// faces first with [`Face::has_order`].
    pub(crate) fn branch_assignments(&self) -> Vec<Vec<(usize, bool)>> {
        self.branches
            .iter()
            .map(|branch| branch.cube.literals())
            .collect()
    }

    /// Substitute an endpoint for a dimension variable.
    ///
    /// Branches that constrain the variable to the opposite endpoint are
    /// discarded; surviving branches drop the literal. The result is
    /// re-normalised by absorption.
    pub fn subst(&self, index: usize, end: bool) -> Face {
        if index >= self.cube_vars {
            return self.clone();
        }
        let mut branches = Vec::new();
        for branch in &self.branches {
            if branch.cube.zeros.contains(index) && end {
                continue;
            }
            if branch.cube.ones.contains(index) && !end {
                continue;
            }
            let mut cube = branch.cube.clone();
            cube.zeros.clear(index);
            cube.ones.clear(index);
            branches.push(Branch {
                cube,
                order: branch.order.clone(),
            });
        }
        branches.sort_by_cached_key(|a| a.key());
        branches.dedup_by_key(|a| a.key());
        let mut out: Vec<Branch> = Vec::new();
        for branch in branches {
            // Absorption in a disjunction: a branch that implies another is
            // redundant, so the more general branch is the one kept.
            if out.iter().any(|old| branch.implies(old)) {
                continue;
            }
            out.retain(|old| !old.implies(&branch));
            out.push(branch);
        }
        Face {
            cube_vars: self.cube_vars,
            order_vars: self.order_vars,
            branches: out,
        }
    }

    /// Substitute a dimension term for a variable in every branch.
    ///
    /// Endpoints and single variables stay cube constraints. A compound
    /// De Morgan target expands through the lattice laws:
    /// `(r and s = 1) = (r = 1) and (s = 1)`, `(r or s = 0) = (r = 0) and
    /// (s = 0)`, and the duals; `(not r = e) = (r = 1 - e)`.
    pub(crate) fn substitute(&self, index: usize, target: &Dim) -> Option<Face> {
        if target.is_zero() {
            return Some(self.subst(index, false));
        }
        if target.is_one() {
            return Some(self.subst(index, true));
        }
        if !self.mentions(index) {
            return Some(self.clone());
        }
        let mut branches: Vec<Branch> = Vec::new();
        let mut cube_vars = self.cube_vars;
        for branch in &self.branches {
            let mut rest = branch.cube.clone();
            let mut end: Option<bool> = None;
            if branch.cube.zeros.contains(index) {
                rest.zeros.clear(index);
                end = Some(false);
            }
            if branch.cube.ones.contains(index) {
                rest.ones.clear(index);
                end = Some(true);
            }
            let Some(end) = end else {
                branches.push(branch.clone());
                continue;
            };
            let cubes = Self::endpoint_face_cubes(target, end)?;
            for cube in cubes {
                if let Some(merged) = rest.merge(&cube) {
                    for (variable, _) in merged.literals() {
                        cube_vars = cube_vars.max(variable + 1);
                    }
                    branches.push(Branch {
                        cube: merged,
                        order: branch.order.clone(),
                    });
                }
            }
        }
        branches.sort_by_cached_key(|a| a.key());
        branches.dedup_by_key(|a| a.key());
        let mut out: Vec<Branch> = Vec::new();
        for branch in branches {
            // Absorption in a disjunction: a branch that implies another is
            // redundant, so the more general branch is the one kept.
            if out.iter().any(|old| branch.implies(old)) {
                continue;
            }
            out.retain(|old| !old.implies(&branch));
            out.push(branch);
        }
        Some(Face {
            cube_vars,
            order_vars: self.order_vars,
            branches: out,
        })
    }

    /// The cubes of the face `target = end`, for a compound De Morgan term.
    fn endpoint_face_cubes(target: &Dim, end: bool) -> Option<Vec<Cube>> {
        if target.is_zero() {
            return Some(if end {
                Vec::new()
            } else {
                vec![Cube::default()]
            });
        }
        if target.is_one() {
            return Some(if end {
                vec![Cube::default()]
            } else {
                Vec::new()
            });
        }
        let clauses = target.literal_clauses();
        const LIMIT: usize = 1024;
        if end {
            // (dim = 1) = or over clauses of (clause = 1); a clause is a
            // conjunction of literals.
            let mut out = Vec::new();
            for clause in &clauses {
                let mut cube = Cube::default();
                for (variable, positive) in clause {
                    cube.set(*variable, *positive);
                }
                out.push(cube);
            }
            Some(out)
        } else {
            // (dim = 0) = and over clauses of (clause = 0); each clause is a
            // disjunction, so the expansion is a product of choices.
            let mut out: Vec<Cube> = vec![Cube::default()];
            for clause in &clauses {
                let mut next: Vec<Cube> = Vec::new();
                for base in &out {
                    for (variable, positive) in clause {
                        let mut cube = base.clone();
                        cube.set(*variable, !*positive);
                        next.push(cube);
                    }
                    if next.len() > LIMIT {
                        return None;
                    }
                }
                out = next;
            }
            Some(out)
        }
    }

    /// Whether the conjunction of two faces has no cube model.
    pub fn disjoint(&self, other: &Face) -> bool {
        for a in &self.branches {
            for b in &other.branches {
                if a.cube.merge(&b.cube).is_some() {
                    return false;
                }
            }
        }
        true
    }

    /// Whether the face constrains a dimension variable.
    pub(crate) fn mentions(&self, index: usize) -> bool {
        self.branches
            .iter()
            .any(|branch| branch.cube.contains(index))
    }

    /// `∀i.φ`: keep the branches that do not constrain `i`.
    pub fn forall_cube(&self, index: usize) -> Result<Face, Failure> {
        if index >= self.cube_vars {
            return Err(Failure::new(
                Kind::IllScoped,
                "SC.0",
                "dimension out of scope",
            ));
        }
        let branches = self
            .branches
            .iter()
            .filter(|branch| !branch.cube.contains(index))
            .cloned()
            .collect();
        Ok(Face {
            cube_vars: self.cube_vars,
            order_vars: self.order_vars,
            branches,
        })
    }
}

/// Face compiler and solver.
pub struct Solver {
    remaining: u64,
}

impl Solver {
    pub fn new(steps: u64) -> Self {
        Self { remaining: steps }
    }

    fn spend(&mut self, work: u64) -> Result<(), Failure> {
        self.remaining = self
            .remaining
            .checked_sub(work)
            .ok_or_else(|| Failure::new(Kind::ResourceLimit, "RS.7", "face budget exhausted"))?;
        Ok(())
    }

    pub fn compile(
        &mut self,
        formula: &Formula,
        cube_vars: usize,
        order_vars: usize,
    ) -> Result<Face, Failure> {
        if cube_vars > 4096 {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "RS.6",
                "too many cube dimensions",
            ));
        }
        if order_vars > 62 {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "FO.7",
                "too many order coordinates",
            ));
        }
        let branches = self.dnf(formula, false, cube_vars, order_vars, 0)?;
        let branches = self.normalize(branches, order_vars)?;
        Ok(Face {
            cube_vars,
            order_vars,
            branches,
        })
    }

    fn dnf(
        &mut self,
        formula: &Formula,
        negated: bool,
        cube_vars: usize,
        order_vars: usize,
        depth: u32,
    ) -> Result<Vec<Branch>, Failure> {
        self.spend(1)?;
        if depth > 64 {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "RS.6",
                "face formula too deep",
            ));
        }
        match formula {
            Formula::Top => Ok(if negated {
                Vec::new()
            } else {
                vec![Branch::default()]
            }),
            Formula::Bottom => Ok(if negated {
                vec![Branch::default()]
            } else {
                Vec::new()
            }),
            Formula::Endpoint(index, end) => {
                if *index >= cube_vars {
                    return Err(Failure::new(
                        Kind::IllScoped,
                        "SC.0",
                        "dimension out of scope",
                    ));
                }
                let end = if negated { !*end } else { *end };
                let mut cube = Cube::default();
                cube.set(*index, end);
                Ok(vec![Branch {
                    cube,
                    order: Vec::new(),
                }])
            }
            Formula::Le(a, b) => {
                if negated {
                    return Err(Failure::new(
                        Kind::IllScoped,
                        "SC.0",
                        "directed shapes are positive: no negated order atom",
                    ));
                }
                if *a >= order_vars + 2 || *b >= order_vars + 2 {
                    return Err(Failure::new(
                        Kind::IllScoped,
                        "SC.0",
                        "order coordinate out of scope",
                    ));
                }
                Ok(vec![Branch {
                    cube: Cube::default(),
                    order: vec![Edge(*a, *b)],
                }])
            }
            Formula::Not(inner) => self.dnf(inner, !negated, cube_vars, order_vars, depth + 1),
            Formula::And(a, b) => {
                if negated {
                    let mut left = self.dnf(a, true, cube_vars, order_vars, depth + 1)?;
                    let mut right = self.dnf(b, true, cube_vars, order_vars, depth + 1)?;
                    left.append(&mut right);
                    Ok(left)
                } else {
                    let left = self.dnf(a, false, cube_vars, order_vars, depth + 1)?;
                    let right = self.dnf(b, false, cube_vars, order_vars, depth + 1)?;
                    let mut out = Vec::new();
                    for x in &left {
                        for y in &right {
                            self.spend(1)?;
                            if let Some(cube) = x.cube.merge(&y.cube) {
                                let mut order = x.order.clone();
                                order.extend(&y.order);
                                order.sort_unstable();
                                order.dedup();
                                out.push(Branch { cube, order });
                                if out.len() > 1024 {
                                    return Err(Failure::new(
                                        Kind::ResourceLimit,
                                        "RS.6",
                                        "too many face branches",
                                    ));
                                }
                            }
                        }
                    }
                    Ok(out)
                }
            }
            Formula::Or(a, b) => {
                if negated {
                    let left = self.dnf(a, true, cube_vars, order_vars, depth + 1)?;
                    let right = self.dnf(b, true, cube_vars, order_vars, depth + 1)?;
                    let mut out = Vec::new();
                    for x in &left {
                        for y in &right {
                            self.spend(1)?;
                            if let Some(cube) = x.cube.merge(&y.cube) {
                                let mut order = x.order.clone();
                                order.extend(&y.order);
                                order.sort_unstable();
                                order.dedup();
                                out.push(Branch { cube, order });
                                if out.len() > 1024 {
                                    return Err(Failure::new(
                                        Kind::ResourceLimit,
                                        "RS.6",
                                        "too many face branches",
                                    ));
                                }
                            }
                        }
                    }
                    Ok(out)
                } else {
                    let mut left = self.dnf(a, false, cube_vars, order_vars, depth + 1)?;
                    let mut right = self.dnf(b, false, cube_vars, order_vars, depth + 1)?;
                    left.append(&mut right);
                    Ok(left)
                }
            }
        }
    }

    fn normalize(
        &mut self,
        branches: Vec<Branch>,
        order_vars: usize,
    ) -> Result<Vec<Branch>, Failure> {
        let mut sorted = branches;
        sorted.sort_by_cached_key(|a| a.key());
        let mut out: Vec<Branch> = Vec::new();
        for branch in sorted {
            if !self.consistent(&branch.order, &[], order_vars)? {
                continue;
            }
            // Absorption in a disjunction: a branch that implies another is
            // redundant, so the more general branch is the one kept.
            if out.iter().any(|old| branch.implies(old)) {
                continue;
            }
            out.retain(|old| !old.implies(&branch));
            out.push(branch);
            if out.len() > 1024 {
                return Err(Failure::new(
                    Kind::ResourceLimit,
                    "RS.6",
                    "too many face branches",
                ));
            }
        }
        Ok(out)
    }

    fn consistent(
        &mut self,
        weak: &[Edge],
        strict: &[Edge],
        order_vars: usize,
    ) -> Result<bool, Failure> {
        let n = order_vars + 2;
        self.spend((n * n) as u64)?;
        let mut reach = [0u64; 64];
        for (index, row) in reach.iter_mut().enumerate().take(n) {
            *row = (1u64 << index) | 2;
        }
        reach[0] = if n == 64 { u64::MAX } else { (1u64 << n) - 1 };
        for edge in weak.iter().chain(strict.iter()) {
            reach[edge.0] |= 1u64 << edge.1;
        }
        for pivot in 0..n {
            let via = reach[pivot];
            for row in reach.iter_mut().take(n) {
                if *row & (1u64 << pivot) != 0 {
                    *row |= via;
                }
            }
        }
        let strict_ok = strict
            .iter()
            .all(|edge| reach[edge.1] & (1u64 << edge.0) == 0);
        Ok(reach[1] & 1 == 0 && strict_ok)
    }

    /// `a ⇒ b`.
    pub fn implies(&mut self, a: &Face, b: &Face) -> Result<bool, Failure> {
        if (a.cube_vars, a.order_vars) != (b.cube_vars, b.order_vars) {
            return Err(Failure::new(
                Kind::IllScoped,
                "SC.0",
                "face contexts differ",
            ));
        }
        for base in &a.branches {
            let candidates: Vec<&[Edge]> = b
                .branches
                .iter()
                .filter(|target| base.cube.implies(&target.cube))
                .map(|target| target.order.as_slice())
                .collect();
            if candidates.iter().any(|order| order.is_empty()) {
                continue;
            }
            if self.countermodel(&base.order, &candidates, &mut Vec::new(), b.order_vars)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn countermodel(
        &mut self,
        weak: &[Edge],
        goals: &[&[Edge]],
        strict: &mut Vec<Edge>,
        order_vars: usize,
    ) -> Result<bool, Failure> {
        self.spend(1)?;
        let Some((first, rest)) = goals.split_first() else {
            return Ok(true);
        };
        if strict.len() >= 128 {
            return Err(Failure::new(
                Kind::ResourceLimit,
                "RS.6",
                "order depth exceeded",
            ));
        }
        for edge in *first {
            strict.push(Edge(edge.1, edge.0));
            let consistent = self.consistent(weak, strict, order_vars)?;
            if consistent && self.countermodel(weak, rest, strict, order_vars)? {
                strict.pop();
                return Ok(true);
            }
            strict.pop();
        }
        Ok(false)
    }
}

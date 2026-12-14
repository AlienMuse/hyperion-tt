//! Proof states and tactics.
//!
//! A proof state is a partial term with holes `?n` plus one goal per open
//! hole. Holes are the engine's metavariables; they never reach the kernel.
//! Every hole-free candidate is checked by the kernel when it is placed
//! (through [`Oracle::check`]), and the finished term is checked once more as
//! an ordinary declaration.

use std::collections::HashMap;

use hyperion_front::Sexp;

use crate::oracle::{Hyp, Oracle};
use crate::term::{
    Fresh, alpha, as_atom, atom, fill, form, head, items, list, matches, show, subst, whnf,
};

#[derive(Clone, Debug)]
pub struct Goal {
    pub hole: String,
    pub ctx: Vec<Hyp>,
    pub ty: Sexp,
}

#[derive(Clone)]
pub struct State {
    pub goals: Vec<Goal>,
    pub assigned: HashMap<String, Sexp>,
    pub root: Sexp,
    next: u32,
}

impl State {
    pub fn new(ty: Sexp) -> Self {
        let hole = "?0".to_owned();
        Self {
            goals: vec![Goal {
                hole: hole.clone(),
                ctx: Vec::new(),
                ty,
            }],
            assigned: HashMap::new(),
            root: atom(&hole),
            next: 1,
        }
    }

    fn hole(&mut self) -> String {
        self.next += 1;
        format!("?{}", self.next)
    }

    /// The finished term, when no goal is left.
    pub fn term(&self) -> Option<Sexp> {
        self.goals
            .is_empty()
            .then(|| fill(&self.root, &self.assigned))
    }

    /// The open goals, printed for a failure message.
    pub fn describe(&self) -> String {
        let mut out = String::new();
        for goal in &self.goals {
            for hyp in &goal.ctx {
                out.push_str(&format!("  {} : {}\n", hyp.name, show(&hyp.ty)));
            }
            out.push_str(&format!("  ⊢ {}\n", show(&fill(&goal.ty, &self.assigned))));
        }
        out
    }
}

/// The tactic language, parsed from the `(by …)` block of a theorem.
#[derive(Clone, Debug)]
pub enum Tactic {
    Intro(Vec<String>),
    Intros,
    Exact(Sexp),
    Assumption,
    Refl,
    Split,
    Apply(String),
    Kan(usize),
    Segal(usize),
    Auto(usize),
    First(Vec<Tactic>),
    Try(Box<Tactic>),
    Repeat(Box<Tactic>),
    Seq(Vec<Tactic>),
}

impl Tactic {
    pub fn parse(sexp: &Sexp) -> Result<Tactic, String> {
        let (name, args): (&str, &[Sexp]) = match sexp {
            Sexp::Atom(name) => (name, &[]),
            Sexp::List(parts) => (
                parts
                    .first()
                    .and_then(as_atom)
                    .ok_or_else(|| format!("tactic expected, got {}", show(sexp)))?,
                &parts[1..],
            ),
        };
        let depth = |default: usize| -> Result<usize, String> {
            match args.first() {
                None => Ok(default),
                Some(arg) => as_atom(arg)
                    .and_then(|text| text.parse().ok())
                    .ok_or_else(|| format!("{name}: depth must be a number")),
            }
        };
        let many = || {
            args.iter()
                .map(Tactic::parse)
                .collect::<Result<Vec<_>, _>>()
        };
        let one = || -> Result<Box<Tactic>, String> {
            match args {
                [only] => Ok(Box::new(Tactic::parse(only)?)),
                _ => Err(format!("{name} takes one tactic")),
            }
        };
        Ok(match name {
            "intro" => Tactic::Intro(
                args.iter()
                    .map(|arg| {
                        as_atom(arg)
                            .map(str::to_owned)
                            .ok_or_else(|| "intro takes names".to_owned())
                    })
                    .collect::<Result<_, _>>()?,
            ),
            "intros" => Tactic::Intros,
            "exact" => match args {
                [term] => Tactic::Exact(term.clone()),
                _ => return Err("exact takes one term".to_owned()),
            },
            "assumption" => Tactic::Assumption,
            "refl" => Tactic::Refl,
            "split" => Tactic::Split,
            "apply" => match args {
                [function] => Tactic::Apply(
                    as_atom(function)
                        .ok_or_else(|| "apply takes a name".to_owned())?
                        .to_owned(),
                ),
                _ => return Err("apply takes one name".to_owned()),
            },
            "kan" => Tactic::Kan(depth(3)?),
            "segal" => Tactic::Segal(depth(3)?),
            "auto" => Tactic::Auto(depth(8)?),
            "first" => Tactic::First(many()?),
            "try" => Tactic::Try(one()?),
            "repeat" => Tactic::Repeat(one()?),
            "seq" => Tactic::Seq(many()?),
            other => return Err(format!("unknown tactic {other}")),
        })
    }
}

pub struct Engine<'o> {
    pub oracle: &'o mut Oracle,
    pub fresh: Fresh,
}

impl<'o> Engine<'o> {
    pub fn new(oracle: &'o mut Oracle) -> Self {
        Self {
            oracle,
            fresh: Fresh::new(),
        }
    }

    pub fn run(&mut self, tactic: &Tactic, state: State) -> Result<State, String> {
        match tactic {
            Tactic::Seq(steps) => {
                let mut state = state;
                for step in steps {
                    state = self.run(step, state)?;
                }
                Ok(state)
            }
            Tactic::First(choices) => {
                let mut failures = Vec::new();
                for choice in choices {
                    match self.run(choice, state.clone()) {
                        Ok(next) => return Ok(next),
                        Err(failure) => failures.push(failure),
                    }
                }
                Err(format!(
                    "first: every alternative failed: {}",
                    failures.join("; ")
                ))
            }
            Tactic::Try(inner) => Ok(self.run(inner, state.clone()).unwrap_or(state)),
            Tactic::Repeat(inner) => {
                let mut state = state;
                for _ in 0..256 {
                    if state.goals.is_empty() {
                        break;
                    }
                    match self.run(inner, state.clone()) {
                        Ok(next) => state = next,
                        Err(_) => break,
                    }
                }
                Ok(state)
            }
            Tactic::Auto(depth) => {
                let step = Tactic::First(vec![
                    Tactic::Intro(Vec::new()),
                    Tactic::Refl,
                    Tactic::Assumption,
                    Tactic::Segal(*depth),
                    Tactic::Kan(*depth),
                    Tactic::Split,
                ]);
                self.run(&Tactic::Repeat(Box::new(step)), state)
            }
            _ => {
                let mut state = state;
                if state.goals.is_empty() {
                    return Err("no goals".to_owned());
                }
                let goal = state.goals.remove(0);
                let ty = fill(&goal.ty, &state.assigned);
                let goal = Goal { ty, ..goal };
                self.step(tactic, goal, state)
            }
        }
    }

    /// Run an atomic tactic on the first goal.
    fn step(&mut self, tactic: &Tactic, goal: Goal, mut state: State) -> Result<State, String> {
        match tactic {
            Tactic::Intro(names) => {
                let names = if names.is_empty() {
                    vec![None]
                } else {
                    names.iter().cloned().map(Some).collect()
                };
                let mut goal = goal;
                let mut hole = goal.hole.clone();
                for name in names {
                    let (term, next) = self.intro(&goal, name, &mut state)?;
                    state.assigned.insert(hole, term);
                    hole = next.hole.clone();
                    goal = next;
                }
                state.goals.insert(0, goal);
                Ok(state)
            }
            Tactic::Intros => {
                let mut goal = goal;
                let mut introduced = 0;
                while head(&whnf(&goal.ty, &self.oracle.defs, &mut self.fresh)) == Some("pi") {
                    let (term, next) = self.intro(&goal, None, &mut state)?;
                    state.assigned.insert(goal.hole.clone(), term);
                    goal = next;
                    introduced += 1;
                }
                if introduced == 0 {
                    return Err("intros: the goal is not a function type".to_owned());
                }
                state.goals.insert(0, goal);
                Ok(state)
            }
            Tactic::Exact(term) => self.close(goal, term.clone(), state),
            Tactic::Assumption => {
                let target = whnf(&goal.ty, &self.oracle.defs, &mut self.fresh);
                // Syntactic matches first, then any hypothesis the kernel
                // accepts (definitional equality the engine cannot see).
                let mut order: Vec<&Hyp> = goal.ctx.iter().rev().collect();
                order.sort_by_key(|hyp| {
                    let ty = whnf(&hyp.ty, &self.oracle.defs, &mut Fresh::new());
                    !(alpha(&hyp.ty, &goal.ty) || alpha(&ty, &target))
                });
                for hyp in order {
                    if self
                        .oracle
                        .check(&goal.ctx, &goal.ty, &atom(&hyp.name))
                        .is_ok()
                    {
                        let name = hyp.name.clone();
                        state.assigned.insert(goal.hole.clone(), atom(&name));
                        return Ok(state);
                    }
                }
                Err("assumption: no hypothesis has the goal type".to_owned())
            }
            Tactic::Refl => {
                let target = whnf(&goal.ty, &self.oracle.defs, &mut self.fresh);
                let parts = items(&target);
                if head(&target) != Some("path") || parts.len() != 5 {
                    return Err("refl: the goal is not a path type".to_owned());
                }
                let k = self.fresh.name("k");
                let term = form("plam", vec![list(vec![atom(&k)]), parts[3].clone()]);
                self.close(goal, term, state)
            }
            Tactic::Split => {
                let target = whnf(&goal.ty, &self.oracle.defs, &mut self.fresh);
                let parts = items(&target);
                if head(&target) != Some("sigma") || parts.len() != 3 {
                    return Err("split: the goal is not a Σ type".to_owned());
                }
                let binder = items(&parts[1]);
                let (bound, first_ty) = (as_atom(&binder[0]).unwrap_or_default(), &binder[1]);
                let first = state.hole();
                let second = state.hole();
                let second_ty = subst(&parts[2], bound, &atom(&first), &mut self.fresh);
                state.assigned.insert(
                    goal.hole.clone(),
                    form("pair", vec![atom(&first), atom(&second)]),
                );
                state.goals.insert(
                    0,
                    Goal {
                        hole: second,
                        ctx: goal.ctx.clone(),
                        ty: second_ty,
                    },
                );
                state.goals.insert(
                    0,
                    Goal {
                        hole: first,
                        ctx: goal.ctx,
                        ty: first_ty.clone(),
                    },
                );
                Ok(state)
            }
            Tactic::Apply(function) => self.apply(function, goal, state),
            Tactic::Kan(depth) => {
                let term = crate::kan::kan(self, &goal.ctx, &goal.ty, *depth)?;
                state.assigned.insert(goal.hole, term);
                Ok(state)
            }
            Tactic::Segal(depth) => {
                let term = crate::kan::segal(self, &goal.ctx, &goal.ty, *depth)?;
                state.assigned.insert(goal.hole, term);
                Ok(state)
            }
            _ => unreachable!("combinators are handled by run"),
        }
    }

    /// `intro`: a function goal becomes a λ with one more hypothesis.
    fn intro(
        &mut self,
        goal: &Goal,
        name: Option<String>,
        state: &mut State,
    ) -> Result<(Sexp, Goal), String> {
        let target = whnf(&goal.ty, &self.oracle.defs, &mut self.fresh);
        let parts = items(&target);
        if head(&target) != Some("pi") || parts.len() != 3 {
            return Err(format!(
                "intro: the goal {} is not a function type",
                show(&goal.ty)
            ));
        }
        let binder = items(&parts[1]);
        let bound = as_atom(&binder[0]).unwrap_or_default().to_owned();
        let mut chosen = name.unwrap_or_else(|| bound.clone());
        let taken = |candidate: &str, engine: &Engine| {
            goal.ctx.iter().any(|hyp| hyp.name == candidate)
                || engine.oracle.has_global(candidate)
                || candidate.starts_with('?')
        };
        if taken(&chosen, self) {
            chosen = self.fresh.name(&chosen);
        }
        let hole = state.hole();
        let body = subst(&parts[2], &bound, &atom(&chosen), &mut self.fresh);
        let mut ctx = goal.ctx.clone();
        ctx.push(Hyp {
            name: chosen.clone(),
            ty: binder[1].clone(),
        });
        let term = form("lam", vec![list(vec![atom(&chosen)]), atom(&hole)]);
        Ok((
            term,
            Goal {
                hole,
                ctx,
                ty: body,
            },
        ))
    }

    /// Place a hole-free term, after the kernel accepts it.
    pub fn close(&mut self, goal: Goal, term: Sexp, mut state: State) -> Result<State, String> {
        let pending = |sexp: &Sexp| show(sexp).contains('?');
        if !pending(&goal.ty) && !pending(&term) {
            self.oracle
                .check(&goal.ctx, &goal.ty, &term)
                .map_err(|failure| format!("kernel rejected {}: {failure}", show(&term)))?;
        }
        state.assigned.insert(goal.hole, term);
        Ok(state)
    }

    /// `apply f`: match the codomain of `f` after `n` arguments against the
    /// goal; unmatched arguments become new goals.
    fn apply(&mut self, function: &str, goal: Goal, mut state: State) -> Result<State, String> {
        let ty = goal
            .ctx
            .iter()
            .rev()
            .find(|hyp| hyp.name == function)
            .map(|hyp| hyp.ty.clone())
            .or_else(|| self.oracle.defs.get(function).map(|def| def.ty.clone()))
            .ok_or_else(|| format!("apply: unknown {function}"))?;
        // Peel the Π binders, naming each argument by a pattern variable.
        let mut binders: Vec<(String, Sexp)> = Vec::new();
        let mut codomains = vec![ty.clone()];
        let mut current = ty;
        for _ in 0..16 {
            let target = whnf(&current, &self.oracle.defs, &mut self.fresh);
            let parts = items(&target);
            if head(&target) != Some("pi") || parts.len() != 3 {
                break;
            }
            let binder = items(&parts[1]);
            let bound = as_atom(&binder[0]).unwrap_or_default().to_owned();
            let meta = self.fresh.name("m");
            binders.push((meta.clone(), binder[1].clone()));
            current = subst(&parts[2], &bound, &atom(&meta), &mut self.fresh);
            codomains.push(current.clone());
        }
        for count in (0..=binders.len()).rev() {
            let metas: Vec<String> = binders[..count].iter().map(|(m, _)| m.clone()).collect();
            let mut found = HashMap::new();
            if !matches(&codomains[count], &goal.ty, &metas, &mut found) {
                continue;
            }
            // A match that captured a bound variable of the goal is unusable.
            if found.values().any(|value| show(value).contains('%')) {
                continue;
            }
            let mut args = Vec::with_capacity(count);
            let mut new_goals = Vec::new();
            let mut known: Vec<(String, Sexp)> = Vec::new();
            for (meta, arg_ty) in &binders[..count] {
                let value = match found.get(meta) {
                    Some(value) => value.clone(),
                    None => {
                        let hole = state.hole();
                        let mut hole_ty = arg_ty.clone();
                        for (earlier, value) in &known {
                            hole_ty = subst(&hole_ty, earlier, value, &mut self.fresh);
                        }
                        new_goals.push(Goal {
                            hole: hole.clone(),
                            ctx: goal.ctx.clone(),
                            ty: hole_ty,
                        });
                        atom(&hole)
                    }
                };
                known.push((meta.clone(), value.clone()));
                args.push(value);
            }
            let term = if args.is_empty() {
                atom(function)
            } else {
                let mut parts = vec![atom(function)];
                parts.extend(args);
                list(parts)
            };
            if new_goals.is_empty() {
                return self.close(goal, term, state);
            }
            state.assigned.insert(goal.hole.clone(), term);
            for (index, new_goal) in new_goals.into_iter().enumerate() {
                state.goals.insert(index, new_goal);
            }
            return Ok(state);
        }
        Err(format!(
            "apply: no instance of {function} has the goal type {}",
            show(&goal.ty)
        ))
    }
}

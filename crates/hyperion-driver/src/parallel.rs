//! Deterministic parallel checking (H1-1).
//!
//! The kernel's judgement is prefix-cumulative: a declaration is checked
//! against the environment built by the declarations before it. The driver
//! therefore partitions the program into **closed blocks**: a block is a run
//! of consecutive declarations together with their dependency prefix. Blocks
//! are independent of each other (a later declaration can only depend on
//! earlier ones), so they may be checked concurrently, each in its own arena.
//!
//! Verdicts are collected into a vector indexed by declaration and merged in
//! declaration order, so the result does not depend on the thread count, on
//! scheduling, or on which worker finished first.
//!
//! A block that fails is re-checked declaration by declaration, so a rejection
//! is always attributed to the first declaration that the kernel rejects —
//! exactly as the reference per-declaration checker reports it.

use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

use hyperion_kernel::Limits;

/// Stack of every checker thread: RS.5 asks callers for at least 8 MiB, and
/// debug builds need more per frame. Only address space is reserved.
pub const CHECKER_STACK: usize = 64 << 20;

use crate::cache::{Cache, LimitsDigest, digests};
use crate::{DeclVerdict, Program, Verdict, check_one};

/// One closed block: the declarations it produces and the source to compile.
#[derive(Clone, Debug)]
struct Block {
    members: Vec<usize>,
    /// The indices that make up `source`, in order.
    indices: Vec<usize>,
    source: String,
}

/// Group the program into closed blocks of at most `block` declarations.
fn blocks(program: &Program, block: usize) -> Vec<Block> {
    let block = block.max(1);
    let mut out = Vec::new();
    let mut start = 0;
    while start < program.forms.len() {
        let end = (start + block).min(program.forms.len());
        let members: Vec<usize> = (start..end).collect();
        let mut indices = Vec::new();
        for &member in &members {
            for index in program.closure(member) {
                if !indices.contains(&index) {
                    indices.push(index);
                }
            }
        }
        indices.sort_unstable();
        out.push(Block {
            members,
            source: program.source_for(&indices),
            indices,
        });
        start = end;
    }
    out
}

/// Check every declaration of a block in its own closure.
fn check_individually(block: &Block, program: &Program, limits: &Limits) -> Vec<DeclVerdict> {
    block
        .members
        .iter()
        .map(|&index| check_one(program, index, limits))
        .collect()
}

/// Check a block in one arena, falling back to per-declaration checking when
/// the block as a whole is rejected.
fn check_block(block: &Block, program: &Program, limits: &Limits) -> Vec<DeclVerdict> {
    let outcome = hyperion_front::compile(&block.source).and_then(|bytes| {
        hyperion_kernel::replay(&bytes, limits).map_err(|failure| failure.to_string())
    });
    let Ok(snapshot) = outcome else {
        return check_individually(block, program, limits);
    };
    let mut out = Vec::with_capacity(block.members.len());
    for &member in &block.members {
        let position = block.indices.iter().position(|&index| index == member);
        match position {
            Some(position) if position < snapshot.len() => out.push(DeclVerdict {
                index: member,
                name: snapshot.name(position).unwrap_or("?").to_owned(),
                verdict: Verdict::Accepted,
                normal: snapshot.normal(position).unwrap_or_default(),
            }),
            _ => out.push(DeclVerdict {
                index: member,
                name: format!("decl{member}"),
                verdict: Verdict::Rejected("declaration missing from block snapshot".to_owned()),
                normal: String::new(),
            }),
        }
    }
    out
}

/// The reference checker: every declaration in its own closure, in order.
pub fn check_reference(program: &Program, limits: &Limits) -> Vec<DeclVerdict> {
    (0..program.forms.len())
        .map(|index| check_one(program, index, limits))
        .collect()
}

/// Check the program in blocks across `threads` workers, without a cache.
pub fn check_parallel(program: &Program, limits: &Limits, threads: usize) -> Vec<DeclVerdict> {
    let mut cache = Cache::new();
    check_parallel_with(program, limits, threads, &mut cache)
}

/// Check the program in blocks across `threads` workers, consulting `cache`.
///
/// A declaration is reused only when its digest (text + dependency closure +
/// rule version + limits) matches an entry exactly. Any change in the source,
/// in what it depends on, in the rules, or in the limits forces a low-level
/// re-check.
pub fn check_parallel_with(
    program: &Program,
    limits: &Limits,
    threads: usize,
    cache: &mut Cache,
) -> Vec<DeclVerdict> {
    let limits_digest = LimitsDigest::of(limits);
    let member_digests = digests(program, limits_digest);
    let plan = blocks(program, 8);

    let mut verdicts: Vec<Option<DeclVerdict>> = vec![None; program.forms.len()];
    let mut todo: Vec<usize> = Vec::new();
    for (position, block) in plan.iter().enumerate() {
        let all_cached = block.members.iter().all(|&member| {
            if let Some(entry) = cache.get(member_digests[member]) {
                let mut entry = entry;
                entry.index = member;
                verdicts[member] = Some(entry);
                true
            } else {
                false
            }
        });
        if !all_cached {
            todo.push(position);
        }
    }

    // Lock-free: workers claim blocks through one atomic counter and hand
    // their verdicts back through `join`; every verdict lands at its own
    // declaration index, so the merge order cannot change the result.
    let next = AtomicUsize::new(0);
    let workers = threads.max(1).min(todo.len().max(1));
    let mut checked_blocks: Vec<Vec<DeclVerdict>> = Vec::new();

    thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                thread::Builder::new()
                    .stack_size(CHECKER_STACK)
                    .spawn_scoped(scope, || {
                        let mut done = Vec::new();
                        loop {
                            let slot = next.fetch_add(1, Ordering::SeqCst);
                            if slot >= todo.len() {
                                break;
                            }
                            done.push(check_block(&plan[todo[slot]], program, limits));
                        }
                        done
                    })
                    .expect("spawn a checker thread")
            })
            .collect();
        for handle in handles {
            checked_blocks.extend(handle.join().expect("checker thread"));
        }
    });

    for checked in &checked_blocks {
        for verdict in checked {
            verdicts[verdict.index] = Some(verdict.clone());
        }
    }

    for (member, verdict) in verdicts.iter().enumerate() {
        if let Some(verdict) = verdict {
            cache.insert(member_digests[member], verdict.clone());
        }
    }

    verdicts
        .into_iter()
        .enumerate()
        .map(|(index, verdict)| {
            verdict.unwrap_or(DeclVerdict {
                index,
                name: format!("decl{index}"),
                verdict: Verdict::Rejected("missing verdict".to_owned()),
                normal: String::new(),
            })
        })
        .collect()
}

/// Check one declaration in isolation (the reference unit).
pub fn check_single(program: &Program, index: usize, limits: &Limits) -> DeclVerdict {
    check_one(program, index, limits)
}

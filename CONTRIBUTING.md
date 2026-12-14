# Contributing to Hyperion-TT

Hyperion-TT is a proof-checking kernel. A change is accepted only if it preserves three properties: the kernel stays
inside its line budget, the rule ledger stays fully traced, and the release seal verifies. The development follows the
rules of the kernel itself: nothing enters the accepted path without a rule number, a test, and an entry in the ledger.

## Build and test

```sh
cargo fmt --all -- --check
cargo clippy --offline --all-targets -- -D warnings
cargo test --offline
python tools/lines.py
python tools/ledger_check.py
cargo tree -p hyperion-kernel
```

The kernel crate has no dependencies and no `unsafe` code; a contribution that adds either to
`crates/hyperion-kernel` is not accepted. The other crates are outside the trusted base.

## Adding a library

A library is a file of the surface syntax in `examples/`, ending in `.ht`; `hyperion check examples/<file>.ht`
replays it from the empty snapshot. A new library is welcome when it exercises a rule combination that the existing
libraries do not, or when it states a theorem about the types the kernel decides. Add the file, run the check, and
record the library and its statement count in the pull request.

## Proposing a rule

Every rule of the kernel has an identifier in `ledger/rules.yaml`, with the module that implements it, the tests that
exercise it, and a status. A proposal to add or change a rule is accepted when it carries:

1. the rule identifier and its place in `docs` — for the public record, the rule number and the paper section that
   states it;
2. the implementation, inside the line budget of its module (`tools/lines.py` prints the caps);
3. the tests, including a test that fails when the rule is removed;
4. the ledger entry, so that `python tools/ledger_check.py` prints `ALL TRACED`.

A rule that enlarges the trusted base also enlarges the claim of the kernel; state in the pull request which statement
of the paper it supports and which it would weaken.

## Style

`cargo fmt` and `cargo clippy` at `-D warnings` are gates, not suggestions. Comments state the invariant, not the
history. The surface syntax of the libraries uses lower-case names with hyphens, as in `examples/`.

## Licence

By contributing you agree that your contribution is licensed under the Apache License, Version 2.0 (see `LICENSE`).

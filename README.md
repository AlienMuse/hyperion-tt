<p align="center">
  <img src="assets/banner.png" alt="Hyperion-TT: one trusted core deciding three regimes — strict dependent type theory, De Morgan cubical type theory with Glue, univalence and higher inductive types, and a directed regime with the interval 2, extension types and topes — with search and acceleration outside the trusted base, every output rechecked by the kernel" width="100%">
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25180783"><img src="https://img.shields.io/badge/kernel%20DOI-10.5281%2Fzenodo.25180783-1E5A88?style=flat" alt="Kernel DOI 10.5281/zenodo.25180783"></a>
  <a href="https://doi.org/10.5281/zenodo.25180216"><img src="https://img.shields.io/badge/paper%20DOI-10.5281%2Fzenodo.25180216-1E5A88?style=flat" alt="Paper DOI 10.5281/zenodo.25180216"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/code-Apache%202.0-0A131E?style=flat" alt="Code: Apache 2.0"></a>
  <img src="https://img.shields.io/badge/trusted%20base-11%2C972%20of%2015%2C000%20lines-536372?style=flat" alt="Trusted base: 11,972 of 15,000 lines">
  <img src="https://img.shields.io/badge/tests-277-536372?style=flat" alt="277 tests">
  <img src="https://img.shields.io/badge/dependencies-none-536372?style=flat" alt="No dependencies">
  <img src="https://img.shields.io/badge/Rust-1.100.1-536372?style=flat" alt="Rust 1.100.1">
  <img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="Version 1.0.0">
  <a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
</p>

<p align="center">
  <b><a href="https://doi.org/10.5281/zenodo.25180783">Zenodo</a></b> ·
  <a href="https://doi.org/10.5281/zenodo.25180216">The paper</a> ·
  <a href="SEAL-v1.0.0.sha256">Seal</a> ·
  <a href="README.zh-CN.md">中文版</a>
</p>

# Hyperion-TT

**A verification-first proof-checking kernel for homotopy type theory.**

Vincent Liu · [WiseMotif.ai](https://wisemotif.ai) · Version 1.0.0 · December 2026 · kernel doi:[10.5281/zenodo.25180783](https://doi.org/10.5281/zenodo.25180783) · paper doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)

## What it is

Hyperion-TT is a proof checker for homotopy type theory, written in Rust. One trusted core decides the judgements of three regimes that the systems it is compared with implement separately: strict dependent type theory; De Morgan cubical type theory, with composition, `Glue` types, univalence and higher inductive types; and a directed regime, with the interval `2`, extension types and topes. The kernel decides four judgements and nothing else: type formation, term checking, type equality, and the satisfiability of a face. Everything that surrounds it — the surface parser, the tactic engine, the search accelerators, the driver — is outside the trusted base and untrusted; every answer it produces is rechecked by the kernel before it is shown.

The trusted part is 11,972 lines against a cap of 15,000, counted by `tools/lines.py`, with no dependencies and no `unsafe` code. `cargo tree -p hyperion-kernel` prints the kernel and nothing below it. The cap and the count are gates, not notes: a change that crosses a module budget fails the build of the release.

The design is stated in the paper, [Hyperion-TT: A Verification-First Operating System Kernel for Native Higher Geometry and Machine-Assisted Mathematical Discovery](https://doi.org/10.5281/zenodo.25180216) (35 pages, doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)). The paper is the public design record; this repository is the system it describes.

## The three regimes and the separation discipline

The regimes are composed by a discipline rather than by a union of theories: at most one kind of interval variable is bound in a context. The table is the one the kernel implements.

| Regime | Interval | Rules | What it carries |
|---|---|---|---|
| Strict S | none | none | syntax, algebra, concrete models |
| Cubical C | De Morgan `I` | `Path`, `comp`, `Glue`/`ua` | spaces, paths, the univalent fragment |
| Directed D | ordered `2` | `≤`, `Empty`, arrows `Hom` | directed intervals and arrows |

The separation is what allows one core to decide three theories without a translation layer. The cost is recorded in the paper: the meta-theory of the combined calculus is not mechanized, and the combination is justified by the models and by the tests, not by a theorem of the kernel.

## The trusted base and the rule set

Every rule of the kernel is recorded in [`ledger/rules.yaml`](ledger/rules.yaml): the rule, the clause of the calculus it implements, the module that implements it, the tests that exercise it, and its status. `python tools/ledger_check.py` must print `ALL TRACED`: the ledger has 133 entries and every one of them is traced to code and to a test.

Univalence is a theorem in the libraries, not an axiom of the kernel: the library [`examples/ua-two-sided.ht`](examples/ua-two-sided.ht) derives `Σ (u : Equiv A B → A = B). isEquiv u` without axioms, with one reduction rule added to the calculus: transport along `ua` computes definitionally (the rule of the paper's §3.4). That rule is the one claim of the system without an external check — the paper gives the argument for it, Cubical Agda rejects the open instance the kernel accepts, and the comparison is recorded in [`crosscheck/`](crosscheck/) rather than smoothed over.

The kernel is shown to reject what it should reject. The tests include statements that fail when a rule is removed, the side conditions of composition were audited and a defect in them was found and repaired (the record is in the paper, §6), and the surface parser is fuzzed with random bytes and mutated packages. The external comparison is with Cubical Agda 2.8.0 (build `3d04bac`, cubical library 0.9) and Rzk 0.11.4 on shared statements; the agreements and the two differences are in [`crosscheck/`](crosscheck/).

## Contents of the repository

| Path | Contents |
|---|---|
| [`crates/hyperion-kernel/`](crates/hyperion-kernel/) | the trusted kernel: arena, faces, evaluation, checking, composition, `Glue`, higher inductive types, the directed regime |
| [`crates/hyperion-front/`](crates/hyperion-front/) | the surface syntax and the expander (untrusted) |
| [`crates/hyperion-tactic/`](crates/hyperion-tactic/) | the tactic engine: oracle-style LCF, every candidate replayed by the kernel (untrusted) |
| [`crates/hyperion-driver/`](crates/hyperion-driver/) | parallel replay and the content-addressed cache (untrusted) |
| [`crates/hyperion-cli/`](crates/hyperion-cli/) | the command line, the MCP server, the benchmark binary (untrusted) |
| [`examples/`](examples/) | the 28 libraries of the surface language, replayed from the empty snapshot |
| [`bench/baseline.tsv`](bench/baseline.tsv) | the benchmark reference table |
| [`ledger/rules.yaml`](ledger/rules.yaml) | the rule ledger: rule, module, tests, status |
| [`tools/`](tools/) | line audit, ledger check, seal check, the generators of the libraries |
| [`crosscheck/`](crosscheck/) | the Agda and Rzk files of the external comparison, their outputs, and the kernel-side probes |
| [`uabeta-probe/`](uabeta-probe/) | a copy of the kernel in which the `uaβ` rule can be switched off, with the experiment of the paper |
| [`accel-gpu/`](accel-gpu/) | the GPU filter, a separate workspace with dependencies, outside the trusted base |
| [`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) | the seal: the SHA-256 of every file of version 1.0.0 |

The internal design documents and the change records of the development are not published; the paper is the design record, and a few comments in the sealed sources still point to those documents for a fuller account. The Chinese edition of this page is [`README.zh-CN.md`](README.zh-CN.md).

## How to reproduce and verify

The four commands of the paper's appendix must succeed:

```sh
cargo test --offline
./target/release/hyperion check examples/ua-two-sided.ht
./target/release/hyperion-bench bench/baseline.tsv
cargo tree -p hyperion-kernel
```

The first runs 277 tests in 42 suites. The second replays a library from the empty snapshot; every file of `examples/` replays the same way. The third compares a run against the reference table; its protocol is below. The fourth prints the kernel and no dependency.

The seal is the freeze of the release: [`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) lists the SHA-256 of every file, and `python tools/verify_seal.py` checks the tree against it and fails on a changed, a missing or an added file. The kernel sources are byte for byte the sources of the development seal; the release adds the English and Chinese READMEs, the licences, the citation record, the CI workflow and the seal itself, and publishes no internal design document.

Continuous integration runs on `ubuntu-latest`: `cargo fmt --all -- --check`, `cargo clippy --offline --all-targets -- -D warnings`, `cargo test --offline`, the replay of the 28 libraries, and the dependency tree. The kernel was developed and measured on Windows x86-64 with rustc 1.100.1; before this workflow passes, no Linux execution is claimed for it, and the paper says the same.

## Performance and its protocol

The benchmark has four generators of packages and three sizes. In *shared* each declaration applies the identity to the previous one, so the declarations form a chain; *paths* consists of constant paths in `Bool`; *comps* of compositions in `Bool` with one wall on the top face; in *independent* every declaration depends on one common identity. The sizes are 256, 512 and 1024 declarations. Each cell runs 5 times as warm-up and 30 times, after one discarded round; a cell reports the median and the 95th percentile of a cold replay, the arena nodes at the end, and the number of declarations. The measure of memory is the arena, not the resident memory of the process.

The reference table, release build, Windows 11, 20 hardware threads, sequential cold replay, at 256 declarations:

| Family | P50 | P95 |
|---|---:|---:|
| shared | 571 µs | 700 µs |
| paths | 889 µs | 1079 µs |
| comps | 1137 µs | 1223 µs |
| independent | 545 µs | 629 µs |

The protocol has a 15 % criterion against the table, and it earned its place: it exposed a regression of 5–20 % that the unit tests had missed, and the change that removed it is in the record. The protocol detects a regression on one machine; it makes no statement about the speed of the kernel relative to any other system.

The search accelerators outside the trusted base filter candidates on SIMD lanes, on threads, and on a GPU through a wgpu compute shader; the kernel rechecks every candidate they submit. The GPU result is negative and is reported as such: on the search spaces measured, the shader resident on the device is faster than the lane-wise version at 2^20 tables, and at 2^24 it is close to a 20-thread CPU but does not exceed it. `accel-gpu/` is a separate workspace with dependencies and is not part of the CI job.

## Scope and boundaries

The kernel is a system, and the release makes no claim beyond it. In particular:

- **No mathematical discovery is claimed.** The words "machine-assisted mathematical discovery" in the title name the intended application, not a result of this release; the paper reports a system.
- **The meta-theory is not mechanized.** The combination of the three regimes is justified by models and tests, not by a proof in a proof assistant.
- **`uaβ` has no external confirmation.** Definitional `uaβ` is a rule of the kernel, justified by the argument of the paper; no external system confirms it, and Cubical Agda rejects the open instance.
- **Linux is a target, not a report.** The Linux check of version 1.0.0 was a compilation and linting for `x86_64-unknown-linux-gnu` with no execution; the CI workflow is the first Linux run, and its result is reported when it has one.
- **The GPU is a negative result.** No speed-up over the multithreaded CPU is claimed.
- **No performance comparison with other systems.** The benchmark table is a protocol for regression on one machine, not a comparison.

## Authorship and the use of AI

WiseMotif.ai is an AI-native company, and the research and the implementation reported here were carried out throughout with AI assistance, including the GAI-MUA engine for search, for reasoning and for formal verification. The ideas, the framework and the theory of the kernel originate with the author, who is responsible for the system and for the paper. The work is protected by copyright.

## Citation

```bibtex
@software{Liu2026HyperionTT,
  author    = {Liu, Vincent},
  title     = {Hyperion-TT: A Verification-First Operating System Kernel for Native Higher Geometry and Machine-Assisted Mathematical Discovery},
  year      = {2026},
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25180783},
  url       = {https://doi.org/10.5281/zenodo.25180783}
}
```

The paper carries its own DOI, [10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216); `CITATION.cff` records both.

## Licence

The source code of this repository is released under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)); see [`NOTICE`](NOTICE). The text of the paper is distributed under the Creative Commons Attribution 4.0 International licence, as printed on its copyright page. The licences are those the two records carry at Zenodo.

<p align="center">
  <img src="assets/banner.png" alt="Hyperion-TT：一个可信核判定三个 regime——严格依赖类型论；带 Glue、单价性与高阶归纳类型的 De Morgan 立方类型论；以及带区间 2、扩展类型与 tope 的定向 regime——搜索与加速在可信基之外，结果一律由内核重检" width="100%">
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25180783"><img src="https://img.shields.io/badge/kernel%20DOI-10.5281%2Fzenodo.25180783-1E5A88?style=flat" alt="内核 DOI 10.5281/zenodo.25180783"></a>
  <a href="https://doi.org/10.5281/zenodo.25180216"><img src="https://img.shields.io/badge/paper%20DOI-10.5281%2Fzenodo.25180216-1E5A88?style=flat" alt="论文 DOI 10.5281/zenodo.25180216"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/code-Apache%202.0-0A131E?style=flat" alt="代码：Apache 2.0"></a>
  <img src="https://img.shields.io/badge/trusted%20base-11%2C972%20of%2015%2C000%20lines-536372?style=flat" alt="可信基：15,000 行中的 11,972 行">
  <img src="https://img.shields.io/badge/tests-277-536372?style=flat" alt="277 项测试">
  <img src="https://img.shields.io/badge/rules-133%20traced-536372?style=flat" alt="133 条规则，全部有追踪">
  <img src="https://img.shields.io/badge/dependencies-none-536372?style=flat" alt="零依赖">
  <img src="https://img.shields.io/badge/Rust-1.100.1-536372?style=flat" alt="Rust 1.100.1">
  <img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="版本 1.0.0">
  <a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
</p>

<p align="center">
  <b><a href="https://doi.org/10.5281/zenodo.25180783">Zenodo</a></b> ·
  <a href="https://doi.org/10.5281/zenodo.25180216">论文</a> ·
  <a href="SEAL-v1.0.0.sha256">封印</a> ·
  <a href="README.md">English</a>
</p>

# Hyperion-TT

**面向同伦类型论的验证优先证明检查内核。**

Vincent Liu · [WiseMotif.ai](https://wisemotif.ai) · 版本 1.0.0 · 2026 年 12 月 · 内核 doi:[10.5281/zenodo.25180783](https://doi.org/10.5281/zenodo.25180783) · 论文 doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)

<p align="center">
  <img src="assets/architecture.png" alt="架构：源码、解析与展开、tactic 引擎、搜索加速在可信基之外；可信基之内，一个内核判定类型形成、项检查、类型相等与面可满足性，覆盖严格、立方与定向三个 regime" width="100%">
</p>

## 目录

- [Hyperion-TT 是什么](#hyperion-tt-是什么)
- [架构：一个可信核，三个 regime](#架构一个可信核三个-regime)
- [可信基与规则台账](#可信基与规则台账)
- [单价性是一条定理](#单价性是一条定理)
- [仓库内容](#仓库内容)
- [复现与验证](#复现与验证)
- [性能与它的协议](#性能与它的协议)
- [可信基之外的搜索](#可信基之外的搜索)
- [范围与边界](#范围与边界)
- [发布状态](#发布状态)
- [作者与 AI 的使用](#作者与-ai-的使用)
- [引用](#引用)
- [许可](#许可)

## Hyperion-TT 是什么

Hyperion-TT 是用 Rust 写的同伦类型论证明检查器。它只回答一个问题，并以判定而非搜索的方式作答：在给定上下文与约束下，该类型是否接纳该项。系统的其余部分只负责把该问题提交给内核，并使内核的结论可被解读。

内核只判定四类判断：类型形成、项检查、类型相等与面可满足性。它没有依赖，不含 `unsafe` 代码，`cargo tree -p hyperion-kernel` 只打印内核本身，其下没有任何依赖项。它的源码是 11,972 行，上限 15,000 行，由 `tools/lines.py` 统计；上限是发布的门禁，不是附注；越过模块预算的改动会使构建失败。

内核之外是不被信任的部分：surface 解析器与展开器、tactic 引擎、搜索加速器、并行驱动与缓存、命令行与 MCP 服务器。它们产出的每一个答案——一个类型、一个证明、一个失败的目标、一个反例——在显示之前都由内核重放并重检。该层的错误只造成时间损失，不会进入任何结论。

系统设计陈述于论文，[*Hyperion-TT: A Verification-First Operating System Kernel for Native Higher Geometry and Machine-Assisted Mathematical Discovery*](https://doi.org/10.5281/zenodo.25180216)（35 页，doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)，Hexagon `2612.01993`）。论文是公开的设计记录，本仓库是其描述之系统的实现。

| 一览 | |
|---|---|
| 可信基 | 15,000 行中的 11,972 行，零依赖，无 `unsafe` |
| 判断 | 类型形成 · 项检查 · 类型相等 · 面可满足性 |
| Regime | 严格 · De Morgan 立方 · 定向，每个上下文只用一种 |
| 规则 | 133 条，每条都追踪到模块与测试 |
| 测试 | 42 个套件 277 项，另有 28 个库从空快照重放 |
| 接口 | 命令行、库 crate、面向语言模型的 MCP 服务器 |
| 许可 | 代码 Apache-2.0，论文 CC BY 4.0 |

## 架构：一个可信核，三个 regime

与它对照的系统各自实现一种理论，或者把几种理论放在各自的内核后面。Hyperion-TT 以单个内核判定三个 regime，并以纪律而非翻译层将三者分开：**一个上下文里最多绑定一种区间变量**。每条判断只在严格、立方或定向之一中作出，不混合。

| Regime | 区间 | 规则 | 承载什么 |
|---|---|---|---|
| 严格 **S** | 无 | 无 | 语法、代数、具体模型 |
| 立方 **C** | De Morgan `I` | `Path`、`comp`、`Glue`、`ua` | 空间、路径、单价片段 |
| 定向 **D** | 有序 `2` | `≤`、`Empty`、箭头 `Hom` | 定向区间、扩展类型、tope |

这一分离使单个内核无需翻译层即可判定三种理论，同时也构成其代价：组合的元理论没有被机械化。组合由模型与测试保证，而不是由内核里的一条定理保证。论文在演算一节陈述这条边界；本 README 对该边界不作任何弱化表述。

## 可信基与规则台账

内核的每一条规则都记在 [`ledger/rules.yaml`](ledger/rules.yaml)：规则、符号与标题、实现它的模块、检验它的测试、以及它的状态。`python tools/ledger_check.py` 必须打印 `ALL TRACED`；台账有 133 条，任何一条指向不存在的测试，或代码里有一条规则没有对应条目，检查都会失败。台账即可信基的阅读审计：代码说明其行为，台账说明每一行为何被允许存在。

单价性是库里的定理，不是内核的公理。库 [`examples/ua-two-sided.ht`](examples/ua-two-sided.ht) 在没有公理的情况下推出

```text
Σ (u : Equiv A B → A = B). isEquiv u
```

它依赖演算里新增的一条归约规则：沿 `ua` 的 transport 按定义计算。这条规则是整个系统唯一没有外部确认的断言。论文给出了对它的论证；Cubical Agda 拒绝内核接受的 open instance；对照连同相关文件与输出记录在 [`crosscheck/`](crosscheck/) 中。不接受这条规则的读者可以在 [`uabeta-probe/`](uabeta-probe/) 中禁用它——那是为该项实验专门构建的内核副本——并观察哪些证明因此不再通过检查。

内核亦经测试验证会拒绝应当拒绝的输入。测试包含在删除某条规则后即失败的陈述，以及按写法即应失败的陈述；复合的侧面条件经审计，发现并修复了一处缺陷，修复记录见论文。surface 解析器用随机字节与变异包做模糊测试。外部对照是 Cubical Agda 2.8.0（构建 `3d04bac`，cubical 库 0.9）与 Rzk 0.11.4 在共同陈述上的结果；一致之处与两处差异都在 [`crosscheck/`](crosscheck/)。

## 单价性是一条定理

这一区别值得单独说明。在这个系统里，单价性不是假设，也不是内核的公理：它在库里、对库所承载的类型被证明。内核补充的不是陈述，而是让证明走通的计算规则——`uaβ`——这条规则的代价，是没有外部系统确认它。论文给出其论证；探针允许将其移除；对照记录给出其他系统的结论。

## 仓库内容

| 路径 | 内容 |
|---|---|
| [`crates/hyperion-kernel/`](crates/hyperion-kernel/) | 可信内核：arena、面、求值、检查、复合、`Glue`、高阶归纳类型、定向 regime |
| [`crates/hyperion-front/`](crates/hyperion-front/) | surface 语法与展开器（不可信） |
| [`crates/hyperion-tactic/`](crates/hyperion-tactic/) | tactic 引擎：oracle 式 LCF，每个候选都由内核重放（不可信） |
| [`crates/hyperion-driver/`](crates/hyperion-driver/) | 并行重放与按内容寻址的缓存（不可信） |
| [`crates/hyperion-cli/`](crates/hyperion-cli/) | 命令行、MCP 服务器、基准程序（不可信） |
| [`examples/`](examples/) | surface 语言的 28 个库，从空快照重放 |
| [`bench/baseline.tsv`](bench/baseline.tsv) | 基准参照表 |
| [`ledger/rules.yaml`](ledger/rules.yaml) | 规则台账：规则、模块、测试、状态 |
| [`tools/`](tools/) | 行数审计、台账检查、封印检查、库的生成器 |
| [`crosscheck/`](crosscheck/) | 外部对照的 Agda 与 Rzk 文件、它们的输出、以及内核侧的探针 |
| [`uabeta-probe/`](uabeta-probe/) | 可禁用 `uaβ` 规则的内核副本，附论文的实验 |
| [`accel-gpu/`](accel-gpu/) | GPU 过滤器，独立工作区、带依赖，在可信基之外 |
| [`assets/`](assets/) | 本页的横幅、社交预览与架构图 |
| [`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) | 封印：版本 1.0.0 每个文件的 SHA-256 |

内部设计文档与开发的变更记录不公开。论文是设计记录；封版源码里少数注释仍指向那些文档，以作更完整的说明。本页的英文版是 [`README.md`](README.md)。

## 复现与验证

论文附录的四条命令，在本仓库的检出上必须成功：

```sh
cargo test --offline
./target/release/hyperion check examples/ua-two-sided.ht
./target/release/hyperion-bench bench/baseline.tsv
cargo tree -p hyperion-kernel
```

第一条跑 42 个套件 277 项测试。第二条从空快照重放一个库；`examples/` 的每个文件都以同样方式重放，28 个全部在 CI 里重放。第三条按下面的协议把一次运行与参照表对照。第四条打印内核，没有依赖。

封印固定这次发布：[`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) 列出树中每个文件的 SHA-256，`python tools/verify_seal.py` 拿树与它对照，遇到改动、缺失或新增的文件都会失败。内核源码与开发封印逐字节相同。发布新增中英文 README、图、许可、引用记录、CI 工作流与封印本身，不发布任何内部设计文档。

持续集成在 `ubuntu-latest` 上运行：`cargo fmt --all -- --check`、`cargo clippy --offline --all-targets -- -D warnings`、`cargo test --offline`、28 个库的重放，以及依赖树。内核在 Windows x86-64、rustc 1.100.1 上开发与测量；这个工作流是第一次 Linux 运行，已经通过。`accel-gpu/` 是带依赖的独立工作区，不在 CI 任务里。

## 性能与它的协议

基准有四个包生成器与三种规模。*shared* 里每个声明把恒等作用在前一个上，声明连成一条链；*paths* 是 `Bool` 里的常路径；*comps* 是 `Bool` 里顶面带一堵墙的复合；*independent* 里每个声明都依赖同一个共享恒等。规模是 256、512、1024 个声明。每个单元先预热 5 次，再运行 30 次，并丢弃一轮；每个单元报告冷重放的中位数与 95 分位数、结束时 arena 的节点数以及声明数。内存口径是 arena，不是进程的常驻内存。

参照表，release 构建，Windows 11，20 个硬件线程，顺序冷重放，256 个声明：

| 族 | P50 | P95 |
|---|---:|---:|
| shared | 571 µs | 700 µs |
| paths | 889 µs | 1079 µs |
| comps | 1137 µs | 1223 µs |
| independent | 545 µs | 629 µs |

协议相对参照表设定 15% 的判据，并已证明其必要性：它发现了一次单元测试未能察觉的 5–20% 回归，移除该回归的改动亦在记录中。协议检测的是单机上的回归；它对内核相对于任何别的系统的速度不作陈述，这里也不作。

## 可信基之外的搜索

tactic 引擎与搜索加速器是大部分工作发生的地方，而这些都不被信任。候选可以在 SIMD 通道上、跨线程、以及通过 wgpu 计算着色器在 GPU 上被过滤；无论它们提交什么，内核都重放并重检。加速器只缩小搜索的范围，不能改变其给出的答案；该层的缺陷属于性能缺陷，不影响可靠性。

GPU 的结果为否定结果，按否定结果报告。在测量过的搜索空间上，常驻设备的着色器在 2^20 张表时比按通道的版本快约 1.6 倍；在 2^24 时接近 20 线程 CPU，但没有超过它。本发布不声称对多线程 CPU 的加速，也不作任何系统间的比较。

## 范围与边界

内核是一个系统，本发布不作超出该系统的声明。具体而言：

- **不声称任何数学发现。** 标题中的“machine-assisted mathematical discovery”指向预期应用，并非本次发布的结果；论文报告的是一套系统。
- **元理论没有被机械化。** 三个 regime 的组合由模型与测试支撑，而非由证明助手中的证明支撑。
- **`uaβ` 没有外部确认。** 按定义的 `uaβ` 是内核的一条规则，由论文的论证支持；没有外部系统确认它，Cubical Agda 拒绝那个 open instance。
- **Linux 是报告过的运行，不是承诺。** 版本 1.0.0 在 Windows x86-64 上开发与测量；CI 工作流是第一次 Linux 运行，在 `ubuntu-latest` 上通过。
- **GPU 是否定结果。** 不声称对多线程 CPU 的加速。
- **不与任何其他系统作性能比较。** 基准表是单机回归协议，不是系统比较。

## 发布状态

| 项 | 现状 |
|---|---|
| 内核 v1.0.0 | doi:[10.5281/zenodo.25180783](https://doi.org/10.5281/zenodo.25180783)，连同源码包归档在 Zenodo |
| 论文 v1.0.0 | doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)，35 页，Hexagon 编号 `2612.01993` |
| 源码 | 本仓库，由 [`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) 封印 |
| 持续集成 | `ubuntu-latest`：格式、lint、测试、28 个库、依赖树 |
| 论文仓库 | [`AlienMuse/hyperion-tt-paper`](https://github.com/AlienMuse/hyperion-tt-paper) |

## 作者与 AI 的使用

WiseMotif.ai 是一家 AI 原生公司，这里报告的研究与实现全程都有 AI 辅助，包括用于搜索、推理与形式验证的 GAI-MUA 引擎。内核的想法、框架与理论出自作者，作者对系统与论文负责。作品受版权保护。

## 引用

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

论文有自己的 DOI，[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)；`CITATION.cff` 两个都记。

## 许可

本仓库源码以 Apache License 2.0（[`LICENSE`](LICENSE)）发布，见 [`NOTICE`](NOTICE)。论文正文以 Creative Commons Attribution 4.0 International 许可分发，如版权页所印。两项许可与 Zenodo 两条记录所载一致。

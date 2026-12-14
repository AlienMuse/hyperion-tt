<p align="center">
  <img src="assets/banner.png" alt="Hyperion-TT：一个可信核判定三个 regime——严格依赖类型论；带 Glue、单价性与高阶归纳类型的 De Morgan 立方类型论；以及带区间 2、扩展类型与 tope 的定向 regime——搜索与加速在可信基之外，结果一律由内核重检" width="100%">
</p>

<p align="center">
  <a href="https://doi.org/10.5281/zenodo.25180783"><img src="https://img.shields.io/badge/kernel%20DOI-10.5281%2Fzenodo.25180783-1E5A88?style=flat" alt="内核 DOI 10.5281/zenodo.25180783"></a>
  <a href="https://doi.org/10.5281/zenodo.25180216"><img src="https://img.shields.io/badge/paper%20DOI-10.5281%2Fzenodo.25180216-1E5A88?style=flat" alt="论文 DOI 10.5281/zenodo.25180216"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/code-Apache%202.0-0A131E?style=flat" alt="代码：Apache 2.0"></a>
  <img src="https://img.shields.io/badge/trusted%20base-11%2C972%20of%2015%2C000%20lines-536372?style=flat" alt="可信基：11,972 / 15,000 行">
  <img src="https://img.shields.io/badge/tests-277-536372?style=flat" alt="277 个测试">
  <img src="https://img.shields.io/badge/dependencies-none-536372?style=flat" alt="无依赖">
  <img src="https://img.shields.io/badge/Rust-1.100.1-536372?style=flat" alt="Rust 1.100.1">
  <img src="https://img.shields.io/badge/version-1.0.0-536372?style=flat" alt="版本 1.0.0">
  <a href="https://orcid.org/0009-0000-8718-222X"><img src="https://img.shields.io/badge/ORCID-0009--0000--8718--222X-A6CE39?style=flat" alt="ORCID 0009-0000-8718-222X"></a>
</p>

<p align="center">
  <b><a href="https://doi.org/10.5281/zenodo.25180783">Zenodo</a></b> ·
  <a href="https://doi.org/10.5281/zenodo.25180216">论文</a> ·
  <a href="SEAL-v1.0.0.sha256">封版</a> ·
  <a href="README.md">English</a>
</p>

# Hyperion-TT

**验证优先的同伦类型论证明检查内核。**

Vincent Liu · [WiseMotif.ai](https://wisemotif.ai) · 版本 1.0.0 · 2026 年 12 月 · 内核 doi:[10.5281/zenodo.25180783](https://doi.org/10.5281/zenodo.25180783) · 论文 doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)

## 它是什么

Hyperion-TT 是用 Rust 写成的同伦类型论证明检查器。一个可信核判定三个 regime——与它比较的系统分别实现这三个 regime——的判定：严格依赖类型论；带合成、`Glue` 类型、单价性与高阶归纳类型的 De Morgan 立方类型论；以及带区间 `2`、扩展类型与 tope 的定向 regime。内核只判定四件事：类型形成、项检查、类型相等、面可满足。围绕它的一切——表面语法解析器、tactic 引擎、搜索加速器、驱动层——都在可信基之外、均不可信；它们给出的每个答案在显示之前都由内核重检。

可信部分是 11,972 行，上限 15,000 行，由 `tools/lines.py` 计数，没有任何依赖，也没有 `unsafe` 代码。`cargo tree -p hyperion-kernel` 只打印内核，下面没有任何东西。上限与计数是门禁，不是备注：越过某个模块预算的改动会让发布构建失败。

设计写在论文 [Hyperion-TT: A Verification-First Operating System Kernel for Native Higher Geometry and Machine-Assisted Mathematical Discovery](https://doi.org/10.5281/zenodo.25180216)（35 页，doi:[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)）里。论文是公开的设计记录；本仓库是它所描述的系统。

## 三个 regime 与分离纪律

这些 regime 不是靠理论的并集组合，而是靠一条纪律：一个上下文最多绑定一种区间变量。下表就是内核实现的表。

| regime | 区间 | 规则 | 承载 |
|---|---|---|---|
| 严格 S | 无 | 无 | 语法、代数、具体模型 |
| 立方 C | De Morgan `I` | `Path`、`comp`、`Glue`/`ua` | 空间、路径、单价性片段 |
| 定向 D | 正序 `2` | `≤`、`Empty`、箭头 `Hom` | 定向区间与箭头 |

分离正是让一个核判定三个理论而不需要翻译层的原因。代价记在论文里：组合演算的元理论没有被机械化，组合的正确性由模型与测试支撑，而不是由内核的一条定理支撑。

## 可信基与规则集

内核的每条规则都记录在 [`ledger/rules.yaml`](ledger/rules.yaml)：规则、它实现的演算条款、实现它的模块、检验它的测试，以及状态。`python tools/ledger_check.py` 必须打印 `ALL TRACED`：台账有 133 个条目，每一个都追溯到代码与测试。

单价性在库里是定理，不是内核的公理：库 [`examples/ua-two-sided.ht`](examples/ua-two-sided.ht) 在没有公理的情况下推出 `Σ (u : Equiv A B → A = B). isEquiv u`，而演算只多加了一条归约规则：沿 `ua` 的传输按定义计算（论文 §3.4 的规则）。那条规则是系统中唯一没有外部确认的断言——论文给出了它的论证，Cubical Agda 拒绝内核接受的那个开放实例，比较记录在 [`crosscheck/`](crosscheck/) 里，不粉饰。

内核被证明会拒绝它应当拒绝的东西。测试里包含“去掉规则就失败”的陈述；复合的侧条件经过审计，其中的一个缺陷被找到并修复（记录在论文 §6）；表面解析器用随机字节与变异包做模糊测试。外部比较是与 Cubical Agda 2.8.0（build `3d04bac`，cubical 库 0.9）和 Rzk 0.11.4 在共同陈述上进行的；一致之处与分歧都在 [`crosscheck/`](crosscheck/) 里。

## 仓库内容

| 路径 | 内容 |
|---|---|
| [`crates/hyperion-kernel/`](crates/hyperion-kernel/) | 可信内核：arena、面、求值、检查、合成、`Glue`、高阶归纳类型、定向 regime |
| [`crates/hyperion-front/`](crates/hyperion-front/) | 表面语法与展开器（不可信） |
| [`crates/hyperion-tactic/`](crates/hyperion-tactic/) | tactic 引擎：神谕式 LCF，每个候选都由内核重放（不可信） |
| [`crates/hyperion-driver/`](crates/hyperion-driver/) | 确定性并行回放与内容寻址缓存（不可信） |
| [`crates/hyperion-cli/`](crates/hyperion-cli/) | 命令行、MCP 服务、基准程序（不可信） |
| [`examples/`](examples/) | 表面语言的 28 个库，从空快照回放 |
| [`bench/baseline.tsv`](bench/baseline.tsv) | 基准参照表 |
| [`ledger/rules.yaml`](ledger/rules.yaml) | 规则台账：规则、模块、测试、状态 |
| [`tools/`](tools/) | 行数审计、规则追溯、封版复核、库的生成器 |
| [`crosscheck/`](crosscheck/) | 外部比较的 Agda 与 Rzk 文件、它们的输出，以及内核侧的探针 |
| [`uabeta-probe/`](uabeta-probe/) | 可以关掉 `uaβ` 规则的内核副本，附论文中的实验 |
| [`accel-gpu/`](accel-gpu/) | GPU 过滤器，带依赖的独立工作区，在可信基之外 |
| [`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) | 封版：1.0.0 每个文件的 SHA-256 |

内部的设计文档与开发期的变更记录不公开；论文就是设计记录，封版源码里少数注释仍指向那些文档以作更完整的说明。本页的中文版是 [`README.zh-CN.md`](README.zh-CN.md)。

## 如何复现与核验

论文附录的四条命令必须成功：

```sh
cargo test --offline
./target/release/hyperion check examples/ua-two-sided.ht
./target/release/hyperion-bench bench/baseline.tsv
cargo tree -p hyperion-kernel
```

第一条运行 42 个套件里的 277 个测试。第二条从空快照回放一个库；`examples/` 的每个文件都以同样方式回放。第三条把一次运行与参照表比较；协议见下。第四条打印内核，没有任何依赖。

封版是这次发布的冻结：[`SEAL-v1.0.0.sha256`](SEAL-v1.0.0.sha256) 列出每个文件的 SHA-256，`python tools/verify_seal.py` 用它对树做核验，文件被改、缺失或多出都会失败。内核源码与开发期封版逐字节相同；发布版增加了英文与中文 README、许可、引用记录、CI 工作流与封版文件本身，并且不公开任何内部设计文档。

持续集成在 `ubuntu-latest` 上运行：`cargo fmt --all -- --check`、`cargo clippy --offline --all-targets -- -D warnings`、`cargo test --offline`、28 个库的回放、依赖树。内核在 Windows x86-64 上用 rustc 1.100.1 开发与测量；在这个工作流通过之前，不声称它在 Linux 上运行过，论文的说法与此相同。

## 性能与协议

基准有四类包的生成器与三档规模。*shared* 里每个声明把恒等函数作用在上一个声明上，声明构成一条依赖链；*paths* 由 `Bool` 里的常路径组成；*comps* 由 `Bool` 里带一条顶面壁的合成组成；*independent* 里每个声明只依赖一个共同的恒等定义。规模是 256、512、1024 条声明。每个格子预热 5 次、正式 30 次，之前丢弃一整轮；一个格子报告冷回放的中位数与 95 分位、结束时的 arena 节点数、以及声明数。内存的口径是 arena，不是进程的常驻内存。

参照表，release 构建，Windows 11，20 个硬件线程，顺序冷回放，256 条声明：

| 族 | P50 | P95 |
|---|---:|---:|
| shared | 571 µs | 700 µs |
| paths | 889 µs | 1079 µs |
| comps | 1137 µs | 1223 µs |
| independent | 545 µs | 629 µs |

协议对参照表设有 15% 的判据，而且它证明了自己的价值：它暴露了单元测试漏掉的 5–20% 的回归，去掉该回归的改动在记录里。协议检测的是一台机器上的回归；它对内核相对于任何其他系统的速度不作任何陈述。

可信基之外的搜索加速器在 SIMD 通道（lanes）上、在线程上、以及通过 wgpu 计算着色器在 GPU 上过滤候选；内核重检它们提交的每个候选。GPU 的结果是负结果，并照实报告：在所测量的搜索空间上，常驻设备的着色器在 2^20 张表时快于 lanes 版本，在 2^24 时接近 20 线程 CPU 但没有超过。`accel-gpu/` 是带依赖的独立工作区，不在 CI 任务里。

## 范围与边界

内核是一个系统，发布不超出它作任何断言。具体地：

- **不声称任何数学发现。** 题名里的“machine-assisted mathematical discovery”命名的是目标应用领域，不是本次发布的结果；论文报告的是一个系统。
- **元理论没有被机械化。** 三个 regime 的组合由模型与测试支撑，而不是由证明助手中的证明支撑。
- **`uaβ` 没有外部确认。** 定义性 `uaβ` 是内核的一条规则，由论文的论证支撑；没有任何外部系统确认它，Cubical Agda 拒绝那个开放实例。
- **Linux 是目标，不是报告。** 1.0.0 的 Linux 检查是对 `x86_64-unknown-linux-gnu` 的编译与 lint，没有执行；CI 工作流是第一次 Linux 运行，有结果时照实报告。
- **GPU 是负结果。** 不声称超过多线程 CPU。
- **不与任何其他系统作性能比较。** 基准表是一台机器上的回归协议，不是比较。

## 作者身份与 AI 的使用

WiseMotif.ai 是一家 AI 原生公司，这里报告的研究与实现全程有 AI 辅助，包括 GAI-MUA 引擎在搜索、推理与形式验证上的辅助。想法、框架与内核理论出自作者，作者对系统与论文负责。作品受版权保护。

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

论文有自己的 DOI，[10.5281/zenodo.25180216](https://doi.org/10.5281/zenodo.25180216)；`CITATION.cff` 记录两者。

## 许可

本仓库的源码以 Apache License 2.0 发布（[`LICENSE`](LICENSE)）；见 [`NOTICE`](NOTICE)。论文正文以 Creative Commons Attribution 4.0 International 许可分发，与版权页一致。许可就是两条 Zenodo 记录所载的许可。

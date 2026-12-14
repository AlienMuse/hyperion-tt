# X3 对拍结果：Hyperion-TT 对 Rzk v0.11.4（2026-12-12）

工具见 `TOOLS.md`；文件 `x3/Directed.rzk`、`x3/negative/Reverse.rzk`（取自 `reference/verification/v3/` 的副本，`reference/` 未被改动）、`x3/hyp/*.ht`。

## 一、做了什么

| 项 | Rzk | Hyperion | 结果 |
|---|---|---|---|
| 环境复核：旧记录 `Directed.rzk`（Edge、Fill、Contr、Segal、composite、`Segal Unit`） | `rzk typecheck` 接受 6 个定义，`Everything is ok!` | — | 与 12-09 记录一致 |
| 负例：把 `x → y` 的箭头改标成 `y → x`（`reverse-by-relabel`） | 拒绝：`cannot unify term y with term x` | 拒绝：`TY.24 extension boundary does not match`（`x3/hyp/probe-reverse.ht`） | 两边都拒 |
| 合法对照：同方向的重标 | — | 接受（`x3/hyp/control-same.ht`） | — |
| Segal 条件的陈述 | `Segal A`：对所有可复合的 `f g`，`Fill A x y z f g` 可缩 | `is-segal`：对所有 `f g`，`Σ h. hom2 A x y z f g h` 可缩 | 同一条件；写法不同（Rzk 用 `2×2` 上 `s ≤ t` 的扩展类型，Hyperion 用 `hom2` 扩展类型） |

## 二、没做、不能声称的

- **Segal 结合律没有在 Rzk 里对拍。** 旧 Rzk 记录只含 Segal 的定义与复合，没有结合律；本机没有 sHoTT 标准库。
  在 Rzk 里从零证明结合律需要三单形的角填充与若干引理，不是小工作量，本轮没有做。论文 §9 把它列为未完成。
- Hyperion 的结合律（`text-directed.ht`，24 条，无公理，形状层）只有内核自检，没有外部系统印证。
- `Segal Unit` 在 Rzk 里被接受，Hyperion 的库里没有同一陈述（它证的是 `is-segal-pi`：Π 型保持 Segal），不构成对拍项。
- 注意：`examples/directed.ht` 里的 `arrow-not-invertible` 依赖披露公理 `hom-strict`（C01 只在维层）；不得把它作为无公理结果引用。

## 三、对论文的含义

§9 的未完成清单里，“Rzk 对拍无记录”改写为：“已对拍定义与一个方向相关的负例；结合律未在外部系统复现。”

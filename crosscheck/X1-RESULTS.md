# X1 对拍结果：Hyperion-TT 对 Cubical Agda 2.8.0（2026-12-12）

工具与环境见 `TOOLS.md`。文件：`x1/Crosscheck.agda`（正例，退出码 0）、`x1/neg/*.agda`（负例，各自退出码 42）、
`x1/hyp/*.ht`（Hyperion 一侧的同样探针）。重放命令：

```text
agda.exe --transliterate --no-default-libraries --library-file=../libraries -l cubical-0.9 -i . Crosscheck.agda     # 在 x1/
hyperion check x1/hyp/<probe>.ht                                                                                      # 内核 release 构建
```

## 一、正例：同一陈述，两个系统都接受

Agda 一侧用与 Hyperion 相同形状的定义（`Equiv A B = Σ (f : A → B). ∀ y. isContr (fiber f y)`，宇宙为 `Type`），
证明以库的 `ua`、`pathToEquiv-ua`、`ua-pathToEquiv`、`isoToIsEquiv` 为材料。

| 陈述 | Hyperion（声明数，无公理，冷重放） | Cubical Agda | 结果 |
|---|---|---|---|
| `univalence : Σ (u : Equiv A B → A = B). ∀ P. isContr (Σ e. u e = P)` | `ua-two-sided.ht`，44 | `univalence-stmt`，接受 | 一致 |
| `propext`（命题间双向映射给出相等） | `propext.ht`，28 | `propext-stmt`，接受 | 一致 |
| `transport (ua not) true ≡ false`、`transport (ua not) false ≡ true`（`refl`） | `univalence.ht`，22 | 接受 | 一致 |
| S¹ 泛覆叠：`transport (cong code loop) true ≡ false`（`refl`） | `hits.ht`，31（`winding-is-false`） | 接受（S¹ 由文件内 `data` 声明，本机库副本不含 `Cubical.HITs`） | 一致 |
| `uaβ` 作为**路径**：`transport (ua e) x = e x`，对任意 `e`、`x` | `ua-beta`（端点同） | `uaβ-stmt`，接受 | 一致 |

表述上的两处细节（如实记录）：
1. 宇宙层级：`u e = P` 活在高一层，故可缩性须宇宙多态；Hyperion 为此单设 `is-contr1`。
2. 库的 `isEquiv` 是 `no-eta-equality` 记录；与 Hyperion 的 Σ 形式互转时，一个方向要补一条 `equivEq refl`，不是定义相等。

## 二、负例：Agda 拒绝，Hyperion 同样拒绝

| 写法 | 来源 | Cubical Agda | Hyperion |
|---|---|---|---|
| `comp^i Bool [j=0 ↦ true, j=1 ↦ false] true : true = false`（壁在 `j=1` 处与底不合） | GL.4 缺口探针 2（改前被内核接受） | 拒绝：`true != false of type Bool` | 拒绝：`TY.18` |
| 同一面上两壁取不同值 | 探针 3（改前被接受） | 拒绝：`false != true of type Bool` | 拒绝：`TY.18` |
| `hcomp Bool false [i=1 ↦ true] : false = true`（壁离开底） | 旧单元测试 `q`（改前被当作应通过） | 拒绝 | 拒绝：`TY.18` |
| 合法对照：壁与底相合的 `comp` | — | — | 接受 |

- 探针 3 在 Bool 上同时违反 TY.18（Bool 是集合，任何与底相合的壁在重叠处必然相等），所以两个系统都先在底一致处拒绝；
  单独暴露 GL.4（重叠相容）需要非离散类型，本轮没有做。
- 探针 1（壁的面含合成维度）在 Agda 里无法书写：`hcomp` 的面在维度绑定之外。故不构成对拍项。
- 这三条在 Hyperion 改前都被接受并得到 `true ≡ false`（修复记录见论文 §6，"A defect in the side conditions of composition"）；
  Agda 的拒绝说明这是 Hyperion 检查器的缺口，不是 Agda 的限制。

## 三、分歧：开放的 `uaβ` 作为定义相等

| 写法 | Cubical Agda | Hyperion |
|---|---|---|
| `transport (ua e) x ≡ equivFun e x`，`e`、`x` 为变量，以 `refl` 证 | **拒绝**：`transp (λ i → B) i0 (unglue x) != fst e x` | **接受**（`ua-beta` 的两个端点在转换下相等；论文 §3.4 论证它比命题等式更强） |

观察到的事实：
- 库自己把 `uaβ` 证成 `transportRefl (equivFun e x)`，即只是路径。
- Agda 的规范形停在 `transp (λ i → B) i0 (…)`：对变量类型 `B` 的**常值线上的 `transp` 不归约**。
- Hyperion 的内核有一条专门规则（`value.rs` 的 Glue 合成，“常基、无壁”情形取基元素沿等价的像），其注释写作“CCHM §6”；本记录**没有**这条规则的模型论证。
- Hyperion 对常族的合成按“常族归约”处理（常族归约规则），这是它与 Agda 差异的一个自然来源，但**我们还没有验证这是全部原因**。

**论文含义**：
1. 不得写“Cubical Agda 印证了定义归约的 `uaβ`”；对拍只印证路径版本与闭项计算。
2. 题名所系的核心论断之一“`uaβ` 为定义归约”目前的依据只有内核规则本身与测试，缺模型层面的稳定性论证
   （合成对代换稳定：带壁的一般公式限制到壁面为空时，是否与这条专门规则判断相等）。
3. 建议在写 §3.3 前补一个针对性检查：检查器内的“一般公式限制后”与“专门规则”是否定义相等的探针；
   通过则可写作“一条经检验的转换规则”，不通过则是需要报告的内核问题。

## 四、本轮未做

- 探针 3 的非离散版本（单独压 GL.4）。
- Segal 结合律与 `Two` 的 Rzk 对拍（X3）。
- 本机 cubical 库副本缺 `Cubical.HITs`、`Cubical.Functions.Involution` 等模块，S¹ 与 `notnot` 在文件内自行声明；这不影响陈述，但对拍的是“同一陈述”而非“库里的 S¹”。

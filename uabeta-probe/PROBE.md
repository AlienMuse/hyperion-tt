# uaβ 依赖探针（2026-12-12）

目的：确认“常基、无壁的 Glue 合成专门规则”（`value.rs`，`eval_comp` 内，注释 “Glue composition (CCHM §6) in the constant-base, wall-free case”）在哪些库里是接受所必需的。

做法：把 `baseline-v1.0.0-r2/{crates,Cargo.toml,Cargo.lock}` 复制到本目录，仅在该分支条件里加一个环境变量开关
`std::env::var_os("HYP_NO_UABETA").is_none()`（封版树与基线均未改动）；`cargo build --offline --release`；
对 28 个 examples 各跑一次 `hyperion check`，开与关各一遍，比较输出末行。

结果：28 个库中 24 个输出相同；4 个在关掉规则后失败：

| 库 | 关掉后首个失败的声明 | 首个失败的规则 |
|---|---|---|
| univalence | ua-beta | Path-Ends |
| ua-two-sided | ua-beta | Path-Ends |
| propext | ua-beta | Path-Ends |
| hits | winding-is-false（S¹ 泛覆叠，闭实例 transport code loop true） | Path-Ends |

不受影响：text-directed（Segal 结合律）、universe-composition，及其余 22 个。
注意：`hyperion check` 在首个失败处停止，所以“首个失败的声明”不等于“全部依赖声明”。
通用的五步算法在这些情形不产生 fwd x（报错 “expected (comp (glue-type …) … []) actual ((fst e) x)”），专门规则才使其定义相等。

# 对拍工具记录（X0，2026-12-12）

三个工具安装在临时目录（`cygpath -m` 得到的 Agda 可用路径为绝对路径），不在 PATH；调用一律用全路径。
`/d/TEMP` 是临时目录：若将来丢失，按下表的版本与哈希重建。

| 工具 | 路径 | 版本 | SHA-256（前 20 位） |
|---|---|---|---|
| Agda | `/d/TEMP/hyperion-local-validator/agda.exe` | 2.8.0-3d04bac | `b16a66137a4c9870e3df` |
| Rzk | `/d/TEMP/rzk-v0.11.4/rzk.exe` | v0.11.4（`rzk version` 输出以实跑为准） | `feef0f7560bf0a871a9b` |
| cubical 库 | `/d/TEMP/hyperion-ref-library/cubical-0.9/` | 0.9（`cubical.agda-lib` 的 `name: cubical-0.9`） | 库文件 `cc95fd3ef5ec98226f84` |

库注册：`crosscheck/libraries`（一行，写 `cubical.agda-lib` 的绝对路径）；调用形如

```text
agda.exe --no-default-libraries --library-file=<libraries> -l cubical-0.9 -i <dir> <file>.agda
```

库的编译选项（来自 `cubical.agda-lib`）：`--safe --cubical --no-import-sorts -WnoUnsupportedIndexedMatch --guardedness`。

## 环境复核：重跑 2026-12-09 的旧记录

在 `crosscheck/old/` 的副本里（`reference/` 只读，不在其中运行）：

| 文件 | 期望 | 实测退出码 |
|---|---|---|
| `HyperionReference.agda` | 接受 | 0 |
| `negative/WrongCorner.agda` | 拒绝（退出 42） | 42 |
| `negative/OpenTransport.agda` | 拒绝（退出 42） | 42 |
| `negative/WrongBody.agda`（`--transliterate`） | 拒绝（退出 42） | 42 |

与 `reference/verification/README.md` 的记录一致。

# 椭圆上的三角形计数与斐波那契阈值

[English](README.md) · [六页中文证明](Fibonacci-Ellipse-Verified.pdf) · [Lean 4 源码](FibonacciEllipse.lean) · [验证记录](logs/lean.txt)

问题及达到阈值的构造由 Nilotpal Kanti Sinha 提出。下界证明通过带权和及归纳法完成。源码还证明了几何加强式和两点时的最佳阈值。

- [原题](https://math.stackexchange.com/questions/5153255/)
- [原作者的构造和计数说明](https://math.stackexchange.com/a/5153340)

## 已检查的结论

把从椭圆上 n 个不同点到两焦点的 2n 条距离按标号区分。令 K 为能组成非退化三角形的三元组选法数，L 为 C(2n,3)/4 + n − 2。

- 对 n ≥ 3，存在 K ≤ L 的构型当且仅当 e ≥ 1 − 2/F(n+2)。满足条件时可取 K = L。
- 对 n = 2，存在 K ≤ 1 的构型当且仅当 e ≥ 3/5。原题较弱的必要条件仍成立。
- 对 n ≥ 3，任意构型满足 (1−e) F(n+2) (8/7)^(L−K) ≤ 2。该加强式不适用于 n = 2。

数学证明和核验范围见 `Fibonacci-Ellipse-Verified.pdf`。形式化对象是长半轴为 1、长轴水平且中心在原点的椭圆。把任意椭圆化为此标准位置的刚体运动及整体比例变换是通常的几何归一化步骤，未在 Lean 中另行形式化。统一正比例缩放不会改变任何三角形判定。

## 运行 Lean

源码仅依赖 Mathlib v4.26.0 和对应的 Lean 4.26.0。建议先读文末的 `Ellipse.original_question`、`Ellipse.threshold` 和 `Ellipse.threshold_two`，再查看定义 `K`、`triangles`、`OnEllipse`、`dist` 和 `limit`。三角形按原始距离列表的位置计数。计数分解、排序不变性、下界与构造全部在同一文件内。

已有 Mathlib v4.26.0 工程时，可将 `FibonacciEllipse.lean` 复制到其根目录，执行最后一行检查命令。新建环境时，需安装 Elan 和 Git。在本目录下运行以下命令，首次配置需要网络和数 GB 磁盘空间。

```shell
lake update
lake exe cache get
lake env lean -t0 -j4 -DwarningAsError=true FibonacciEllipse.lean
```

预期进程退出码为 0。六条公理报告均应只含 `propext`、`Classical.choice`、`Quot.sound`。实际检查日志在 `logs/lean.txt`。本地 Git 的证书链验证失败，因此本次取用了 GitHub 对应标签的源码归档和 Mathlib 缓存，直接向 Lean 提供依赖路径，并另用 Lake 的本地依赖清单复跑。上面的在线初始化流程未在此环境完整跑通。项目不包含预编译的证明对象或机器专用路径。

## 独立交叉检查

```shell
python checks/check_ellipse.py
python -m pip install z3-solver==4.15.4.0
python checks/independent.py 15
```

- 第一项使用标准库，需 Python 3.9 或更高版本。程序按 S 和非降序整数组计数，遍历 140,877 组配置，再检查 98 个斐波那契构造。见 `logs/grid.txt`。
- Z3 采用实数线性算术。对每个给定 n，直接构造有序的 2n 个距离并遍历所有下标三元组，对满足 K ≤ L 且 S 严格低于最佳阈值的反例做可满足性判定。允许任意实数，包括非有理数。不依赖 Lean 的递推或计数分解。参数 15 表示从 2 遍历到 15。
- `unsat` 表示相应反例不存在。首轮每项限时 120 秒，n=15 时返回 `unknown`。单独重试该项，限时改为 600 秒，约 278 秒时返回 `unsat`。两个原始日志见 `logs/z3_first_run.txt` 和 `logs/z3_n15_retry.txt`。随附脚本将默认超时设为 600 秒。运行时长随机器变化。超时不构成证明或反例。

## 文件核对

`SHA256SUMS` 记录包内其他文件的摘要。Lean 源码的 SHA-256 为 `a36b0d2557f74b4a8c87c0ce0af21850277fc9e14f50888811e6d988da831142`。在 Windows PowerShell 可使用 `Get-FileHash .\FibonacciEllipse.lean -Algorithm SHA256` 查看。附带的排版源文件 `verified.tex` 使用 XeLaTeX 和 Noto Serif CJK SC、Noto Sans CJK SC。

证明推导和形式化工作使用了 AI 辅助。形式化检查确认了源码所陈述的数学结论。它不确定是否已有他人独立发表相同证明，也不代表同行评审或学术发表。

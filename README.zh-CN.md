# 混合策略下随机最短路博弈的 label-setting 判据

来自 Gaspard 与 Vladimirsky 的论文 *Monotone Causality in Opportunistically Stochastic
Shortest Path Problems* 第 6 节的公开问题 · 使用 lean 4 与 Mathlib 形式化

[English](README.md) · [论文（PDF）](paper/paper.pdf)

| 链接 | 指向 |
| --- | --- |
| **原论文（arXiv）** | [arXiv:2310.14121，*Monotone Causality in Opportunistically Stochastic Shortest Path Problems*](https://arxiv.org/abs/2310.14121) |
| **问题所在段落** | [第 6 节，PDF 第 33 页](https://arxiv.org/pdf/2310.14121#page=33) |
| 期刊版本 | [doi:10.1287/moor.2023.0362](https://doi.org/10.1287/moor.2023.0362)，*Mathematics of Operations Research* 51(3), 1824-1852 (2026)。出版社网站拒绝自动访问（HTTP 403），因此我们没有核实这个链接。 |
| 题库条目 | [AI-in-Math-OR/open-problems-in-or](https://github.com/AI-in-Math-OR/open-problems-in-or) 中的 `W4411674410_p0`（[记录](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4411674410_p0.json)）；题库标注它由论文文本自动生成、未经核实 |

> **原问题。** 作者在第 6 节末尾写道：
> *"Another interesting direction for future work is to find criteria for
> applicability of label-setting to 'stochastic shortest path games,' in which the
> probability distribution over the successor nodes at each stage depends on the
> actions chosen by two antagonistic players [46]. We note that some results on the
> applicability of Dijkstra's method to deterministic games on graphs have been
> developed in the last ten years [7, 11], but the case of general stochastic games
> on graphs remains open."*

这是一个要求给出**判据**的问题，不是有确定答案的是非题。本仓库证明的是：对一类
精确定义的有限博弈，**一个充分判据**，以及它所支持的算法。

| | 本仓库证明的结果 | lean 定理 |
| --- | --- | --- |
| 判据与算法 | 如果有限的、同时行动的零和随机最短路博弈满足*回退与间隔判据*，则 Dial 式的**分桶 label-setting** 运行会定下所有状态，标号非负 | [`main_bucket_run_pathwise_stationary_saddle`](StochasticLabelSetting/Results.lean) |
| 最优策略 | 标号就是博弈的值：存在**平稳**混合策略 $`\sigma^{\ast},\tau^{\ast}`$，使得对对手的**任意历史依赖**混合策略 $`\tau'`$、$`\sigma'`$ 都有 $`J(\sigma^{\ast},\tau')\le U\le J(\sigma',\tau^{\ast})`$；$`J`$ 是无限轨道上的期望总成本（可能为 $`+\infty`$） | 同一定理 |
| 收益的语义 | 无限轨道空间上的期望总成本等于有限时域期望成本的上确界 | [`main_pathPayoff_eq_totalCost`](StochasticLabelSetting/Results.lean) |
| 例子 | 循环例子中的局部 $`2\times2`$ 博弈，双方均匀混合是最优的，值为 $`379/400`$ | [`main_example_exact_value`](StochasticLabelSetting/Results.lean) |

> [!IMPORTANT]
> **哪些已经检查，哪些没有。**
>
> - <strong>计算机已检查：</strong>在 [`StochasticLabelSetting/`](StochasticLabelSetting/) 给出的定义下，
>   上述定理是正确的，由 lean 机械验证，证明只用到标准公理 `propext`、
>   `Classical.choice`、`Quot.sound`。
> - <strong>还没有任何人检查：</strong>这些定义是否确实刻画了原问题。目前没有专家审查过。值得审查的地方：
>   - 博弈是**同时行动**、**混合策略**的；每个状态的值是局部*矩阵博弈*的值。题库对问题的转述把最优性方程写成
>     纯策略的 $`\min_a\max_b`$，那是另一个（相继行动的）方程；二者只在局部博弈有纯鞍点时一致。原论文这一段只说了
>     "两个对立的参与者"。
>   - 阶段成本**严格为正**（题库转述允许 $`\ge 0`$）。
>   - 判据**只是充分条件**；我们不主张它覆盖所有可以 label-setting 的博弈。
>   - "算法"是一个数学规格：暂定标号是标量方程的唯一零点（用选择公理取出）。没有任何运行时间或数值分析的结论。
>   - 论文中的三状态例子**没有**在 lean 中作为一个博弈实例化。已检查的只是它的有理数算术和它的局部 $`2\times2`$ 博弈的鞍点性质。
> - **不主张优先权**，也不声称问题"已解决"：原文要求的是一般意义下的判据，这里只是一类博弈中的一个判据。

## 问题是什么

### 直观描述

Dijkstra 算法按距离从小到大逐个定下节点。对随机最短路问题，同样的一遍扫描方法
（*label setting*）只有在一个状态的值只依赖于已经定下的、更小的值时才成立。
Gaspard 和 Vladimirsky 给出了单个决策者情形的条件。在*博弈*中，两个参与者各自选择行动，
后继分布同时依赖于两者。什么时候仍然可以逐个定下状态？此时值是什么，双方又该怎样行动？

### 精确定义（本仓库处理的一类）

| 对象 | 定义 |
| --- | --- |
| 博弈 | 有限个非终止状态 $`X`$，吸收的终止状态 $`\mathsf T`$；在 $`x\in X`$ 处，Min 与 Max 的行动集 $`A_x`$、$`B_x`$ 有限非空 |
| 一个阶段 | 联合行动 $`(a,b)`$ 的成本为 $`c_x(a,b)>0`$，以概率 $`p_x(a,b,y)`$ 转到 $`y`$；$`p_x(a,b,x)<1`$（允许自环） |
| 策略 | 历史依赖的行为策略：对任意历史类型 $`H`$（带更新规则）中的每个历史 $`h`$ 与每个状态 $`x`$，给出一个混合行动；与 $`h`$ 无关时称**平稳** |
| 收益 | 在 Ionescu-Tulcea 轨道测度上 $`J=\mathbb E[\sum_k c_k]\in[0,\infty]`$ |

#### 局部博弈

局部博弈的收益矩阵为

```math
Q_x(U,u)_{ab}=c_x(a,b)+\sum_{y\ne x}p_x(a,b,y)U_y-(1-p_x(a,b,x))u
```

$`\mathrm{val}`$ 表示双方都可以在完整概率单纯形上选择混合策略时的矩阵博弈值。

#### 判据

对每个行动的每个可能的非自身后继 $`y`$，Min 都有一个确定性回退行动可以到达该后继，成本上界为 $`d_x(y)`$。每个状态都有一条到达 $`\mathsf T`$ 的回退路径。

对所有 $`x,a`$、$`a`$ 的每个非自身后继 $`z`$ 以及 Max 的**每个**行动 $`b`$，都要求满足下式。

```math
c_x(a,b)>\sum_{y\ne z}p_x(a,b,y)\,d_x(y)
```

求和遍历 $`a`$ 的所有非自身后继 $`y`$，其中排除 $`z`$。

#### 标号确定过程

从 $`\{\mathsf T\}`$ 出发，初始标号为 $`0`$。对每个可用状态，只保留后继全部已确定的行。在这个受限矩阵上，*暂定标号*是 $`u\mapsto\mathrm{val}\bigl(Q_x(U,u)\bigr)`$ 的零点。

每次确定一个暂定标号最小的可用状态。**分桶**版本一次确定所有暂定标号落在 $`[k\eta,(k+1)\eta)`$ 内的状态。

完整定义与形式化名称见 [docs/problem.md](docs/problem.md)。

### 一个例子

三个状态 $`x,y,w`$。在 $`x`$ 处，Min 有三个确定性回退（以成本 $`1`$ 分别跳到 $`\mathsf T`$、$`y`$、$`w`$）和两个随机行动；Max 有两个行动。
定下 $`y`$（标号 $`1/10`$）和 $`w`$（标号 $`1/5`$）后，$`x`$ 处的局部博弈各行为
$`(1,1)`$、$`(1.1,1.1)`$、$`(1.2,1.2)`$、$`(\tfrac{53}{50},\tfrac{167}{200})`$、$`(\tfrac{167}{200},\tfrac{53}{50})`$。
双方在两个随机行动上均匀混合是最优的，值为 $`379/400<1`$。转移图含有环 $`x\to y\to x`$。
这个局部博弈在 lean 中已验证（[`Example.lean`](StochasticLabelSetting/Example.lean)），见论文第 8 节。

## 自己运行验证

需要 [elan](https://github.com/leanprover/elan)（会自动安装指定版本的 lean）、`git`、`bash`，以及约 10 GB 磁盘空间。

```sh
git clone https://github.com/riderdecade/stochastic-game-label-setting.git stochastic-game-label-setting
cd stochastic-game-label-setting
bash scripts/verify.sh
```

脚本先下载预编译的 Mathlib，然后依次：

1. 检查源码中没有 `sorry`、新增公理或 `native_decide`；
2. 编译全部模块；
3. 检查主定理，并确认只用到标准公理 `propext`、`Classical.choice`、`Quot.sound`；
4. 从空环境开始用 lean 内核重放证明。

最后输出 `verification PASSED`。没有 `bash` 时可以直接运行第 2 到 4 步：

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## 要相信结果，需要读什么

证明由 lean 检查，但它无法检查陈述是否就是你理解的那个意思。这些陈述依赖下列定义（名称都在命名空间 `MixedLabelSetting` 中）：

| 文件 | 内容 |
| --- | --- |
| [`FiniteGame.lean`](StochasticLabelSetting/FiniteGame.lean) | `Mix`（完整概率单纯形）、`expected`、`ValueCertificate` |
| [`StochasticGame.lean`](StochasticLabelSetting/StochasticGame.lean) | `StochasticGame`（博弈）、`nonselfSupport`、`shiftedPayoff`、**`LabelSettingCriterion`**（判据） |
| [`LabelRun.lean`](StochasticLabelSetting/LabelRun.lean) | `Usable`、`usableRoot`、`tentativeRoot`（暂定标号） |
| [`Value.lean`](StochasticLabelSetting/Value.lean) | `MinHistoryPolicy`、`MaxHistoryPolicy`、`HistoryUpdate`、`horizonCost`、`totalCost`、`bucketRun` |
| [`PathMeasure.lean`](StochasticLabelSetting/PathMeasure.lean) | `GameStep`、`pathMeasure`（Ionescu-Tulcea）、`pathTotalCost` |
| [`Results.lean`](StochasticLabelSetting/Results.lean) | 主要陈述，每条都把完整类型写出来 |

## 全部主要定理

名称均在命名空间 `MixedLabelSetting` 中。

| 定理 | 含义 | 文件 |
| --- | --- | --- |
| `main_bucket_run_pathwise_stationary_saddle` | 分桶运行定下所有状态；对历史依赖的对手存在平稳鞍点，收益取无限轨道上的期望成本 | [Results](StochasticLabelSetting/Results.lean) |
| `main_pathPayoff_eq_totalCost` | 轨道期望总成本 $`=\sup_n`$ 有限时域成本 | [Results](StochasticLabelSetting/Results.lean) |
| `main_example_exact_value` | 例子的局部博弈的值为 $`379/400`$ | [Results](StochasticLabelSetting/Results.lean) |
| `LabelSettingCriterion.bucket_run_pathwise_stationary_saddle` | 第一条背后的定理 | [PathwiseSaddle](StochasticLabelSetting/PathwiseSaddle.lean) |
| `LabelSettingCriterion.bucket_run_stationary_saddle` | 同样的结论，收益用递归定义的 `totalCost` | [Value](StochasticLabelSetting/Value.lean) |
| `StochasticGame.pathMeasure_totalCost_eq_totalCost` | 两种收益的等同 | [FiniteHorizonLaw](StochasticLabelSetting/FiniteHorizonLaw.lean) |
| `LabelSettingCriterion.exists_global_bellman_labels` | 逐个定下状态的运行得到使局部博弈值为零的标号 | [LabelRun](StochasticLabelSetting/LabelRun.lean) |
| `finiteGameCertificate` | 每个有限矩阵博弈都有值证书（不使用极小极大公理） | [Minimax](StochasticLabelSetting/Minimax.lean) |
| `example_exact_value` | `main_example_exact_value` 背后的定理 | [Example](StochasticLabelSetting/Example.lean) |

证明思路见 [docs/proof-overview.md](docs/proof-overview.md)。可读的数学证明见 [paper/paper.pdf](paper/paper.pdf)。

## 与原问题的对应关系

| | 原文（第 6 节） | 本仓库 |
| --- | --- | --- |
| 要求 | 给出 label-setting 适用于有两个对立参与者的随机最短路博弈的判据 | 一个充分判据，附带算法和最优策略 |
| 参与者 | 两个对立参与者，行动决定后继分布 | 同时、私下、混合行动；历史依赖策略；零和 |
| 成本 | 该段未限制；题库写作 $`\ge0`$ | 严格为正 |
| 图 | 一般 | 有限；允许环与自环 |
| 输出 | （未指明） | 值、平稳最优策略、以及定下状态的过程 |

## 尚未确立的内容

- 定义的专家审查，特别是"同时行动的混合策略"与"成本严格为正"这两个选择是否符合原文的措辞；
- 判据是否必要，或是否刻画了可 label-setting 的博弈；成本只要求非负的情形；
- 计算暂定标号的任何复杂度或数值结论；
- 三状态例子作为判据的实例在 lean 内部的验证（只形式化了它的局部算术与局部矩阵博弈）；
- 相对已有文献的优先权。

## 仓库结构

```text
StochasticLabelSetting/
  Results.lean          主要定理，类型完整写出
  FiniteGame.lean       混合策略、矩阵博弈证书
  Minimax.lean          证书的存在性，由凸分离得到
  Margin.lean, Loops.lean, Labels.lean
                        入口检验、标量零点、证书的扩展
  StochasticGame.lean   博弈、判据、局部引理
  LabelRun.lean         暂定标号与逐个定下状态的运行
  Value.lean            历史依赖策略、时域成本、分桶运行与鞍点定理
  PathwiseBridge.lean, PathMeasure.lean, PathInitialLaw.lean, FinitePathLaw.lean,
  PrefixSplit.lean, FiniteStepBridge.lean, FinitePrefixIntegral.lean,
  FiniteHorizonLaw.lean 无限轨道测度及其有限时域分布
  PathwiseSaddle.lean   以轨道收益表述的鞍点定理
  ExampleArithmetic.lean, Example.lean
                        例子的局部算术与矩阵博弈
scripts/                verification
paper/                  论文（PDF）
docs/                   问题陈述、证明概览
```

## 参考文献

- M. E. Gaspard, A. Vladimirsky, *Monotone causality in opportunistically stochastic
  shortest path problems*, Math. Oper. Res. 51(3), 2026. <https://arxiv.org/abs/2310.14121>,
  <https://doi.org/10.1287/moor.2023.0362>
- S. D. Patek, D. P. Bertsekas, *Stochastic shortest path games*, SIAM J. Control Optim.
  37(3), 1999. <https://doi.org/10.1137/S0363012996299557>
- A. Vladimirsky, *Label-setting methods for multimode stochastic shortest path problems
  on graphs*, Math. Oper. Res. 33(4), 2008. <https://doi.org/10.1287/moor.1080.0321>
- H. Yu, *Stochastic shortest path games and Q-learning*, arXiv:1412.8570, 2014.
- E. W. Dijkstra, *A note on two problems in connexion with graphs*, Numer. Math. 1, 1959.
- R. B. Dial, *Algorithm 360: Shortest-path forest with topological ordering*, Commun. ACM
  12(11), 1969.

## 关于

本形式化与论文是在 AI 协助下完成的。欢迎指正与审查，见 [CONTRIBUTING.md](CONTRIBUTING.md)。
引用文件：[CITATION.cff](CITATION.cff)。许可证：[Apache 2.0](LICENSE)。

[`paper/paper.pdf`](paper/paper.pdf) 中的论文使用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。

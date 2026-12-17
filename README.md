# A label-setting criterion for stochastic shortest-path games with mixed actions

Open problem from Gaspard and Vladimirsky, *Monotone Causality in Opportunistically
Stochastic Shortest Path Problems* · Section 6 · formalized in lean 4 with Mathlib

[中文说明](README.zh-CN.md) · [Paper (PDF)](paper/paper.pdf)

| Link | Where it goes |
| --- | --- |
| **Source paper (arXiv)** | [arXiv:2310.14121, *Monotone Causality in Opportunistically Stochastic Shortest Path Problems*](https://arxiv.org/abs/2310.14121) |
| **The passage** | [Section 6, PDF page 33](https://arxiv.org/pdf/2310.14121#page=33) |
| Journal version | [doi:10.1287/moor.2023.0362](https://doi.org/10.1287/moor.2023.0362), *Mathematics of Operations Research* 51(3), 1824-1852 (2026). The publisher site blocks automated requests (HTTP 403), so this link has not been checked by us. |
| Catalog entry | `W4411674410_p0` in [AI-in-Math-OR/open-problems-in-or](https://github.com/AI-in-Math-OR/open-problems-in-or) ([record](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4411674410_p0.json)); the catalog marks it as generated from the paper text and unverified |

> **The question.** The authors write, at the end of Section 6:
> *"Another interesting direction for future work is to find criteria for
> applicability of label-setting to 'stochastic shortest path games,' in which the
> probability distribution over the successor nodes at each stage depends on the
> actions chosen by two antagonistic players [46]. We note that some results on the
> applicability of Dijkstra's method to deterministic games on graphs have been
> developed in the last ten years [7, 11], but the case of general stochastic games
> on graphs remains open."*

This is a request for **criteria**, not a yes/no question. What is proved here is
**one sufficient criterion** for a precisely defined class of finite games, together
with the algorithm it justifies.

| | What is proved here | lean theorem |
| --- | --- | --- |
| Criterion and algorithm | If a finite simultaneous zero-sum stochastic shortest-path game satisfies the *fallback and margin criterion*, a Dial-style **bucket label-setting run** settles every state, with nonnegative labels | [`main_bucket_run_pathwise_stationary_saddle`](StochasticLabelSetting/Results.lean) |
| Optimal play | The labels are the value of the game: there are **stationary** mixed strategies $`\sigma^{\ast},\tau^{\ast}`$ such that $`J(\sigma^{\ast},\tau')\le U\le J(\sigma',\tau^{\ast})`$ against **every history-dependent** mixed strategy $`\tau'`$, $`\sigma'`$ of the opponent; $`J`$ is the expected total cost on infinite trajectories (possibly $`+\infty`$) | the same theorem |
| Payoff semantics | The expected total cost on the infinite trajectory space equals the supremum of the finite-horizon expected costs | [`main_pathPayoff_eq_totalCost`](StochasticLabelSetting/Results.lean) |
| Example | In the local $`2\times2`$ game of the cyclic example the uniform mixtures are optimal and the value is $`379/400`$ | [`main_example_exact_value`](StochasticLabelSetting/Results.lean) |

> [!IMPORTANT]
> **What is checked, and what is not.**
>
> - **Checked by computer:** the theorems above are correct for the definitions in
>   [`StochasticLabelSetting/`](StochasticLabelSetting/). lean verifies this mechanically,
>   and the proofs use only the standard axioms `propext`, `Classical.choice`,
>   `Quot.sound`.
> - **Not checked by anyone yet:** that these definitions capture the question in the
>   source. No expert has reviewed them. Points that deserve review:
>   - The game is **simultaneous** with **mixed** strategies; its value is the value of
>     the local *matrix game* at each state. The catalog's paraphrase of the problem writes
>     the optimality equation with a pure $`\min_a\max_b`$, which is a different (sequential)
>     equation; the two agree only when the local games have pure saddle points. The source
>     text itself only says "two antagonistic players".
>   - Stage costs are **strictly positive** (the catalog paraphrase allows $`\ge 0`$).
>   - The criterion is **sufficient only**; no claim is made that it covers every game for
>     which label-setting works.
>   - The "algorithm" is a mathematical specification: tentative labels are the unique
>     zeros of scalar equations, defined by choice. No running time or numerical analysis
>     is claimed.
>   - The three-state example of the paper is **not** instantiated as a game in lean. What is
>     checked is its rational arithmetic and the saddle property of its local $`2\times2`$ game.
> - **No claim to be first**, and the problem is not claimed to be "solved": the source
>   asks for criteria in general, and this is one criterion in one class.

## The problem

### In words

Dijkstra's algorithm settles nodes one at a time, in increasing order of distance.
For stochastic shortest-path problems the same one-pass method (*label setting*) works
only if the value of a state depends on already-settled, smaller values. Gaspard and
Vladimirsky found conditions for one controller. In a *game*, two players choose
actions and the successor distribution depends on both. When can one still settle states
one by one, and what is then the value and how do the players play?

### Precisely (the class treated here)

| Object | Definition |
| --- | --- |
| Game | finitely many nonterminal states $`X`$, absorbing terminal $`\mathsf T`$; at $`x\in X`$ finite nonempty action sets $`A_x`$ (Min), $`B_x`$ (Max) |
| Stage | joint action $`(a,b)`$ costs $`c_x(a,b)>0`$ and moves to $`y`$ with probability $`p_x(a,b,y)`$; $`p_x(a,b,x)<1`$ (self-loops allowed) |
| Strategies | history-dependent behavior strategies: for every history $`h`$ in an arbitrary history type $`H`$ with an update rule, and every state $`x`$, a mixed action; **stationary** if independent of $`h`$ |
| Payoff | $`J=\mathbb E[\sum_k c_k]\in[0,\infty]`$ on the Ionescu-Tulcea trajectory measure |

#### Local game

The local payoff matrix has entries

```math
Q_x(U,u)_{ab}=c_x(a,b)+\sum_{y\ne x}p_x(a,b,y)U_y-(1-p_x(a,b,x))u
```

$`\mathrm{val}`$ denotes the value of this matrix game when both players may mix over their full probability simplices.

#### Criterion

For every possible nonself successor $`y`$ of every action, Min must have a deterministic *fallback jump* to that successor with cost bounded by $`d_x(y)`$. Every state must have a fallback path to $`\mathsf T`$.

For each $`x,a`$, each nonself successor $`z`$ of $`a`$, and **every** Max action $`b`$, the following margin must hold.

```math
c_x(a,b)>\sum_{y\ne z}p_x(a,b,y)\,d_x(y)
```

The sum runs over the nonself successors $`y`$ of $`a`$ other than $`z`$.

#### Label setting

Start with $`\{\mathsf T\}`$ and label $`0`$. At each usable state, restrict the matrix to rows whose successors are all settled. The *tentative label* is the zero of $`u\mapsto\mathrm{val}\bigl(Q_x(U,u)\bigr)`$ for this restricted matrix.

Settle a usable state with the least tentative label. The **bucket** version settles all states with tentative labels in $`[k\eta,(k+1)\eta)`$ at once.

Full definitions and their formal names: [docs/problem.md](docs/problem.md).

### An example

Three states $`x,y,w`$. At $`x`$, Min has three deterministic fallbacks (cost $`1`$ to $`\mathsf T`$,
$`y`$, $`w`$) and two stochastic actions; Max has two actions. After $`y`$ (label $`1/10`$) and
$`w`$ (label $`1/5`$) are settled, the local game at $`x`$ has the rows
$`(1,1)`$, $`(1.1,1.1)`$, $`(1.2,1.2)`$, $`(\tfrac{53}{50},\tfrac{167}{200})`$, $`(\tfrac{167}{200},\tfrac{53}{50})`$.
Both players mixing uniformly over the stochastic actions is optimal and gives value
$`379/400<1`$. The transition graph has the cycle $`x\to y\to x`$. This local game is
checked in lean ([`Example.lean`](StochasticLabelSetting/Example.lean)); see the paper, Section 8.

## Verify it yourself

You need [elan](https://github.com/leanprover/elan) (it installs the pinned lean
version automatically), `git`, `bash`, and about 10 GB of free disk space.

```sh
git clone https://github.com/riderdecade/stochastic-game-label-setting.git stochastic-game-label-setting
cd stochastic-game-label-setting
bash scripts/verify.sh
```

The script downloads prebuilt Mathlib, then

1. checks that the sources contain no `sorry`, new axiom or `native_decide`;
2. builds every module;
3. checks the main theorems and that they use only the standard axioms
   `propext`, `Classical.choice` and `Quot.sound`;
4. replays the proofs in the lean kernel, starting from an empty environment.

It ends with `verification PASSED`. Without `bash`, run steps 2 to 4 directly:

```sh
lake exe cache get
lake build
lake env lean scripts/CheckTheorems.lean
lake env lean scripts/KernelReplay.lean
```

## What you need to read to trust the result

lean checks the proofs, not that the statements mean what you think. The statements
rest on these definitions (all names are in the namespace `MixedLabelSetting`):

| File | Contents |
| --- | --- |
| [`FiniteGame.lean`](StochasticLabelSetting/FiniteGame.lean) | `Mix` (full probability simplex), `expected`, `ValueCertificate` |
| [`StochasticGame.lean`](StochasticLabelSetting/StochasticGame.lean) | `StochasticGame` (the game), `nonselfSupport`, `shiftedPayoff`, **`LabelSettingCriterion`** (the criterion) |
| [`LabelRun.lean`](StochasticLabelSetting/LabelRun.lean) | `Usable`, `usableRoot`, `tentativeRoot` (tentative labels) |
| [`Value.lean`](StochasticLabelSetting/Value.lean) | `MinHistoryPolicy`, `MaxHistoryPolicy`, `HistoryUpdate`, `horizonCost`, `totalCost`, `bucketRun` |
| [`PathMeasure.lean`](StochasticLabelSetting/PathMeasure.lean) | `GameStep`, `pathMeasure` (Ionescu-Tulcea), `pathTotalCost` |
| [`Results.lean`](StochasticLabelSetting/Results.lean) | the headline statements, each with its full type written out |

## All main theorems

Names are in the namespace `MixedLabelSetting`.

| Theorem | What it says | File |
| --- | --- | --- |
| `main_bucket_run_pathwise_stationary_saddle` | bucket run settles all states; stationary saddle point against history-dependent opponents, for the literal trajectory-expected cost | [Results](StochasticLabelSetting/Results.lean) |
| `main_pathPayoff_eq_totalCost` | trajectory-expected total cost $`=\sup_n`$ of horizon costs | [Results](StochasticLabelSetting/Results.lean) |
| `main_example_exact_value` | the local game of the example has value $`379/400`$ | [Results](StochasticLabelSetting/Results.lean) |
| `LabelSettingCriterion.bucket_run_pathwise_stationary_saddle` | the theorem behind the first line | [PathwiseSaddle](StochasticLabelSetting/PathwiseSaddle.lean) |
| `LabelSettingCriterion.bucket_run_stationary_saddle` | the same with the recursively defined payoff `totalCost` | [Value](StochasticLabelSetting/Value.lean) |
| `StochasticGame.pathMeasure_totalCost_eq_totalCost` | the identification of the two payoffs | [FiniteHorizonLaw](StochasticLabelSetting/FiniteHorizonLaw.lean) |
| `LabelSettingCriterion.exists_global_bellman_labels` | the one-state-at-a-time run produces labels with value-zero local games | [LabelRun](StochasticLabelSetting/LabelRun.lean) |
| `finiteGameCertificate` | every finite matrix game has a value certificate (no minimax axiom) | [Minimax](StochasticLabelSetting/Minimax.lean) |
| `example_exact_value` | the theorem behind `main_example_exact_value` | [Example](StochasticLabelSetting/Example.lean) |

How the proofs work: [docs/proof-overview.md](docs/proof-overview.md). A readable
mathematical proof: [paper/paper.pdf](paper/paper.pdf).

## Relation to the source problem

| | Source (Section 6) | This repository |
| --- | --- | --- |
| Ask | criteria for applicability of label-setting to stochastic shortest-path games with two antagonistic players | one sufficient criterion, with algorithm and optimal strategies |
| Players | two antagonistic players; actions determine the successor distribution | simultaneous, private, mixed actions; history-dependent strategies; zero-sum |
| Costs | not restricted in the passage; the catalog states $`\ge0`$ | strictly positive |
| Graph | general | finite; cycles and self-loops allowed |
| Output | (not specified) | value, stationary optimal strategies, and the settling procedure |

## What is not established

- Expert review of the definitions, in particular the choice of simultaneous mixed play and
  strictly positive costs relative to the source's wording.
- That the criterion is necessary, or characterizes label-settable games; nonnegative costs.
- Any complexity or numerical statement for computing tentative labels.
- The three-state example as an instance of the criterion inside lean (only its local
  arithmetic and local matrix game are formalized).
- Priority over earlier literature.

## Repository layout

```text
StochasticLabelSetting/
  Results.lean          the headline theorems, restated with explicit types
  FiniteGame.lean       mixed strategies, matrix-game certificates
  Minimax.lean          existence of certificates, from convex separation
  Margin.lean, Loops.lean, Labels.lean
                        the entry test, the scalar root, extending certificates
  StochasticGame.lean   the game, the criterion, local lemmas
  LabelRun.lean         tentative labels and the one-state-at-a-time run
  Value.lean            history-dependent policies, horizon costs,
                        the bucket run and the saddle theorem
  PathwiseBridge.lean, PathMeasure.lean, PathInitialLaw.lean, FinitePathLaw.lean,
  PrefixSplit.lean, FiniteStepBridge.lean, FinitePrefixIntegral.lean,
  FiniteHorizonLaw.lean the infinite-trajectory measure and its finite-horizon laws
  PathwiseSaddle.lean   the saddle theorem for the trajectory payoff
  ExampleArithmetic.lean, Example.lean
                        the local arithmetic and matrix game of the example
scripts/                verification
paper/                  the paper (PDF)
docs/                   problem statement, proof overview
```

## References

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

## About

This formalization and paper were developed with AI assistance. Corrections and reviews
are welcome; see [CONTRIBUTING.md](CONTRIBUTING.md). Citation file:
[CITATION.cff](CITATION.cff). License: [Apache 2.0](LICENSE).

The paper in [`paper/paper.pdf`](paper/paper.pdf) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

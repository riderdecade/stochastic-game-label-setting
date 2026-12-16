# The problem and the conventions fixed here

## Source

Mallory E. Gaspard and Alexander Vladimirsky, *Monotone Causality in Opportunistically
Stochastic Shortest Path Problems*
([arXiv:2310.14121](https://arxiv.org/abs/2310.14121); *Mathematics of Operations
Research* 51(3), 1824-1852, 2026, [doi:10.1287/moor.2023.0362](https://doi.org/10.1287/moor.2023.0362)).
The passage is in Section 6 ([PDF page 33](https://arxiv.org/pdf/2310.14121#page=33)):

> Another interesting direction for future work is to find criteria for applicability of
> label-setting to "stochastic shortest path games," in which the probability
> distribution over the successor nodes at each stage depends on the actions chosen by
> two antagonistic players [46]. We note that some results on the applicability of
> Dijkstra's method to deterministic games on graphs have been developed in the last ten
> years [7, 11], but the case of general stochastic games on graphs remains open.

Reference [46] is S. D. Patek and D. P. Bertsekas, *Stochastic shortest path games*,
SIAM J. Control Optim. 37(3), 1999. The problem is catalogued as `W4411674410_p0` in
[open-problems-in-or](https://github.com/AI-in-Math-OR/open-problems-in-or)
([record](https://raw.githubusercontent.com/AI-in-Math-OR/open-problems-in-or/main/data/llm_math_export/problems/W4411674410_p0.json)).
The catalog entry is generated from the paper text and marked unverified. Its
background section writes the one-step equation as
$`U(x)=\min_a\max_b\bigl(C(x,a,b)+\sum_y p(x,a,b,y)U(y)\bigr)`$ with $`C\ge0`$.
The publisher page of the journal version answers automated requests with HTTP 403; the
link has not been checked.

## What kind of statement is asked for

The passage asks for *criteria for applicability* of label setting. It is not a
conjecture with a fixed yes/no answer. Any theorem of the form "under conditions $`\mathcal C`$
on the game, a label-setting method computes the value and optimal strategies" answers a
case of it. The strength of an answer is measured by how wide $`\mathcal C`$ is; the criterion
proved here is one sufficient class, and its restrictions are listed below.

## The game as formalized

All names are in the namespace `MixedLabelSetting`.

| Point | Choice | lean |
| --- | --- | --- |
| States | a finite type `X` of nonterminal states; the terminal state is `none : Option X`, labels and kernels live on `Option X` | `StochasticGame X` |
| Actions | for each `x` finite nonempty types `MinAction x`, `MaxAction x` | `StochasticGame.MinAction`, `.MaxAction` |
| Cost | `cost x a b > 0` for every joint action; the terminal costs nothing | `StochasticGame.cost_pos` |
| Kernel | `transition x a b : Option X → ℝ`, nonnegative, sums to 1; self-loop probability `< 1` | `transition_nonneg`, `transition_total`, `self_lt_one` |
| Mixed actions | probability vectors on the whole action set, no restriction to pure or to supports | `Mix` |
| Matrix-game value | a *value certificate*: mixtures `minMix`, `maxMix` and a number with `minMix` bounding every column from above and `maxMix` bounding every row from below | `ValueCertificate`, `finiteGameCertificate` |
| Nonself support | `y ≠ some x` with `transition x a b y > 0` for some `b` | `StochasticGame.nonselfSupport` |
| Shifted payoff | `cost + Σ_y nonselfMass·U y − (1 − transition x a b (some x))·u` | `StochasticGame.shiftedPayoff` |
| History-dependent strategies | for an arbitrary type `H` of histories and an update `advance h x a b y`, a mixed action for each history and state | `MinHistoryPolicy`, `MaxHistoryPolicy`, `HistoryUpdate` |
| Stationary | the mixture does not depend on the history | the last two conjuncts of the main theorem |
| Recursive payoff | horizon costs by backward recursion, total cost $`=\sup_n`$ of them, in `ENNReal` | `StochasticGame.horizonCost`, `StochasticGame.totalCost` |
| Trajectory payoff | outcomes `GameStep g` = terminal mark or (state, Min action, Max action, successor); Ionescu-Tulcea measure on `ℕ → GameStep g`; the Lebesgue integral (in `ENNReal`) of the sum of stage costs | `StochasticGame.pathMeasure`, `StochasticGame.pathTotalCost` |

## The criterion as formalized

`LabelSettingCriterion g` bundles:

| Field | Meaning |
| --- | --- |
| `fallbackCost x y`, `fallbackGraph` | cost bounds $`d_x(y)`$ and a relation of fallback edges on `Option X` |
| `reachesTerminal` | from every `some x` the terminal is reachable along fallback edges |
| `fallbackAction` | for every fallback edge `(x, y)` a Min action with `transition x a b y = 1` and `cost x a b ≤ fallbackCost x y` for all Max actions `b` |
| `everySuccessorHasFallback` | every nonself successor of every action is a fallback target |
| `margin` | for all `x a z b` with `z ∈ nonselfSupport x a`: $`\sum_{y\in \mathrm{supp}\setminus\{z\}} p_x(a,b,y)\,d_x(y) < c_x(a,b)`$ |

The inequality `margin` is required for every `b`, also for columns with
`transition x a b z = 0`.

## Tentative labels and the bucket run

For a finite set `settled : Finset (Option X)`, a state `x` is `Usable` if
`some x ∉ settled` and some action has `nonselfSupport x a ⊆ settled`. The tentative label
`tentativeRoot settled U x` is the unique zero $`u`$ of the value of the restricted matrix
$`\bigl(\text{shiftedPayoff } x\,U\,u\,a\,b\bigr)_{a\ \text{with support}\subseteq\text{settled},\,b}`$ (existence
and uniqueness: `StochasticGame.restricted_root_exists`, `restricted_root_unique`); the
definition chooses that zero, and returns `0` when `x` is not usable.

`bucketRun η n : BucketState X` (fields `settled`, `label`) starts with `settled = {none}`
and all labels `0`. Step `k+1` uses $`L=k\eta`$: the candidates are the usable `x` with
`tentativeRoot < L + η` (`bucketCandidates`); they are added to `settled` and their labels
are set to their tentative labels (`bucketUpdate`).

## What the formal statement says

`main_bucket_run_pathwise_stationary_saddle` (file [`Results.lean`](../StochasticLabelSetting/Results.lean)):
for every `StochasticGame X`, every `LabelSettingCriterion g`, every history type `H` and
update `advance`, there are `η > 0`, `n : ℕ` and **stationary** policies `σ`, `τ` such that

- `(bucketRun η n).settled = univ`, `(bucketRun η n).label none = 0` and all labels are `≥ 0`;
- for every Max history policy `τ'`, every initial history `h` and state `y : Option X`,
  `∫⁻ pathTotalCost ∂pathMeasure σ τ' advance h y ≤ ofReal (label y)`;
- for every Min history policy `σ'` likewise,
  `ofReal (label y) ≤ ∫⁻ pathTotalCost ∂pathMeasure σ' τ advance h y`.

Consequently the labels are the value of the game (for every `H`, `advance`) and
`(σ, τ)` is a saddle point.

`main_pathPayoff_eq_totalCost` says the trajectory integral equals the recursive
`totalCost` for every pair of history policies.

`main_example_exact_value`: for $`M=\begin{pmatrix}53/50&167/200\\167/200&53/50\end{pmatrix}`$
and uniform mixtures $`u`$: $`\mathrm{expected}\,M\,u\,\tau\le 379/400`$ for every mixture $`\tau`$ of
Max, and $`379/400\le\mathrm{expected}\,M\,\sigma\,u`$ for every mixture $`\sigma`$ of Min.

## How this differs from the source text

| Point | Source | Formalization |
| --- | --- | --- |
| Game | "two antagonistic players" determine the transition probabilities; no further detail in the passage | finite, zero-sum, simultaneous, mixed actions, perfect recall via `H` |
| Pure vs mixed | the catalog paraphrase uses $`\min_a\max_b`$ of pure actions | value of the matrix game with full simplices; pure $`\min\max`$ is the special case in which Max observes Min's action and is a different equation |
| Costs | not restricted in the passage; $`\ge0`$ in the catalog | strictly positive |
| Question type | criteria | a sufficient criterion, justified by an algorithm |
| Payoff | expected total cost until absorption | the same, in $`[0,\infty]`$ |
| Strategies compared | not specified | all history-dependent strategies for every history type and update rule; the saddle strategies are stationary |
| Efficiency | label setting is meant to be efficient | not formalized: no running time, tentative labels are given by exact root oracles |
| Example | none | the local $`2\times2`$ game only |

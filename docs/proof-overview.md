# How the proofs work

Names are relative to the namespace `MixedLabelSetting`; files are under
[`StochasticLabelSetting/`](../StochasticLabelSetting/). The written proof is in
[paper/paper.pdf](../paper/paper.pdf); the section numbers below refer to it.

The statement being proved is: for a game with a `LabelSettingCriterion`, the bucket run
`bucketRun η n` settles every state, and its labels are the value of the game, with
stationary saddle strategies that are optimal against every history-dependent opponent
for the expected total cost on infinite trajectories.

## 1. Matrix games without a minimax axiom (paper, Section 2)

A *value certificate* of a matrix is a pair of mixtures with a number $`v`$ such that Min's
mixture holds every column at most $`v`$ and Max's mixture holds every row at least $`v`$
(`ValueCertificate`, [`FiniteGame.lean`](../StochasticLabelSetting/FiniteGame.lean)). The one-sided
bounds (`ValueCertificate.upper`, `.lower`) and uniqueness of the value are in the same file.
Existence for every finite nonempty real matrix, `finiteGameCertificate`
([`Minimax.lean`](../StochasticLabelSetting/Minimax.lean)), is proved from finite-dimensional
convex separation: the set of payoff vectors of Min's mixtures is compact and convex, and
is separated from the open lower orthant by a hyperplane whose normal gives Max's mixture.

## 2. Local lemmas (paper, Section 4)

- **Entry test.** `positive_new_row` ([`Margin.lean`](../StochasticLabelSetting/Margin.lean)):
  if $`U_z\ge\ell`$ and $`U_y+d_y\ge\ell`$ for the other successors, then the margin inequality
  makes $`c+\sum p\,U-(1-q)\ell`$ strictly positive. No division by $`p(z)`$ occurs, so columns
  with $`p(z)=0`$ are covered. Specialized to games as `LabelSettingCriterion.positive_shift`,
  `newly_usable_positive_shift`, `excluded_row_positive`
  ([`StochasticGame.lean`](../StochasticLabelSetting/StochasticGame.lean)).
- **Scalar root with self-loops.** `shifted_root_unique`, `shifted_root_exists`
  ([`Loops.lean`](../StochasticLabelSetting/Loops.lean)): the value of the shifted matrix drops by
  between $`\varepsilon h`$ and $`h`$ when $`u`$ increases by $`h`$, so it has a unique zero.
  Game versions: `StochasticGame.restricted_root_exists`, `restricted_root_unique`.
- **Fallback bounds.** `fallback_root_upper_bound`, `support_root_upper_bound`,
  `restricted_support_root_upper`: a usable fallback row bounds the tentative label by
  $`U_y+d_x(y)`$.
- **Extending certificates.** `max_witness_survives`, `appended_full_bellman`,
  `restricted_zero_extends` ([`Labels.lean`](../StochasticLabelSetting/Labels.lean)):
  a Max certificate of the old rows stays valid after rows with positive entries are added;
  a zero-value certificate of the eligible rows extends to all rows when the excluded rows
  are positive.

## 3. The one-state-at-a-time run (paper, Section 5)

[`LabelRun.lean`](../StochasticLabelSetting/LabelRun.lean). A `RunState` records the settled set,
the labels and a lower bound `lower` with: settled labels are nonnegative and at most
`lower`, and every usable state has tentative label at least `lower`.

- `exists_RunState_step`: some state is usable (follow a fallback path to the first edge
  into the settled set), and settling a state of least tentative label gives a new run
  state. The case split on whether `x` was already usable is the old-row/new-row argument
  of the paper.
- `exists_complete_run`, `complete_run_bellman`, `exists_global_bellman_labels`: the run
  settles every state, and at the final labels each full local game has a value certificate
  of value zero (the Bellman equation with self-loops). This uses
  `full_bellman_from_root_and_order` in `StochasticGame.lean`.

## 4. From local certificates to the saddle point (paper, Section 6)

[`Value.lean`](../StochasticLabelSetting/Value.lean). Given labels with zero-value local
certificates (`BellmanFamily`), the stationary policies `minPolicy`, `maxPolicy` are formed
from the certificates' mixtures.

- One step: `BellmanFamily.min_one_step`, `max_one_step` (the certificate inequalities averaged
  over the opposing mixture and the successor distribution).
- Min's bound: `min_finite_horizon` gives `horizonCost + horizonPotential ≤ U` for every
  horizon, by induction; hence `horizonCost ≤ U` (`min_horizonCost_le`) and
  `totalCost ≤ ofReal U` (`min_totalCost_le`).
- Max's bound: `max_finite_horizon` gives the reverse inequality `U ≤ horizonCost +
  horizonPotential`. Every stage costs at least a positive constant
  (`exists_uniform_positive_cost`), so `survival_weight_le_horizonCost` bounds the survival
  probability by the cost divided by the horizon, and `horizonPotential_le_survival_mul`
  bounds the potential by a constant times the survival probability. If the total cost is
  finite, `max_label_le_of_bounded_cost` and `max_totalCost_ge` conclude; if it is `⊤` there
  is nothing to prove.
- `LabelSettingCriterion.exists_bellman_family` obtains the family from the run of Section 3.

## 5. The bucket run (paper, Section 7)

- `exists_uniform_margin`, `exists_bucket_threshold`: a width $`\eta>0`$ with
  $`2\eta\le`$ every margin gap (finitely many gaps).
- `bucket_optimal_row_gap`: a row with a successor of label above $`U_x-\eta`$ is strictly
  positive in every column, so Min's optimal mixture gives it weight zero
  (`exists_bellman_bucket_gap`).
- `bucket_candidate_iff_true_bucket`, `bucketCandidates_eq_true_bucket`,
  `bucket_step_settled_eq_prefix`, `bucket_step_labels_correct`: for settled set
  $`\{U<L\}`$ with correct labels, the usable states with tentative label below $`L+\eta`$ are exactly
  those with $`U\in[L,L+\eta)`$ and their tentative labels are exact. Lower bound: restricting
  Min's rows cannot lower the root. Upper bound: the optimal mixture lives on rows whose
  successors are all below $`L`$.
- `bucketRun_invariant`, `bucketRun_complete`: induction over rounds; after $`n`$ rounds with
  $`n\eta>\max U`$ every state is settled with its true label.
- `bucket_run_stationary_saddle`: the combination, for the recursively defined payoff.

## 6. The literal trajectory payoff (paper, Sections 2 and 6)

Files `PathwiseBridge`, `PathMeasure`, `PathInitialLaw`, `FinitePathLaw`, `PrefixSplit`,
`FiniteStepBridge`, `FinitePrefixIntegral`, `FiniteHorizonLaw`.

- `pathwise_lintegral_eq_sup_horizons`: monotone convergence for nonnegative stage costs.
- `stepWeight`, `stepPMF`, `stepKernel`, `pathMeasure`: the one-step law
  $`\sigma\,\tau\,p`$ on outcomes (state, Min action, Max action, successor), the kernels
  indexed by complete prefixes, and the Ionescu-Tulcea measure `Kernel.trajMeasure`.
- `pathMeasure_prefix_singleton_succ`, `pathMeasure_prefix_sum_succ`,
  `pathMeasure_joint_lintegral`: the law of a prefix of length $`n+1`$ is the law of the
  prefix of length $`n`$ times the next one-step law; sums over $`n+1`$ prefixes are split
  into an old prefix and one new outcome (`PrefixSplit.lean`).
- `pathMeasure_finite_horizon_law`: the expected cost of the first $`n`$ outcomes equals
  `horizonCost n`, by induction using the one-step identities.
- `pathMeasure_totalCost_eq_totalCost`: with monotone convergence, the integral of the
  infinite sum equals `totalCost`, also when it is $`+\infty`$.

## 7. The headline

[`PathwiseSaddle.lean`](../StochasticLabelSetting/PathwiseSaddle.lean): `pathPayoff_eq_totalCost`
rewrites `totalCost` as the trajectory integral in the conclusion of
`bucket_run_stationary_saddle`, which gives
`LabelSettingCriterion.bucket_run_pathwise_stationary_saddle`.
[`Results.lean`](../StochasticLabelSetting/Results.lean) restates it with the explicit type.

## 8. The example

[`ExampleArithmetic.lean`](../StochasticLabelSetting/ExampleArithmetic.lean) checks the rational
identities of the example by kernel computation (the entries $`53/50`$ and $`167/200`$, the
mixed value, the margin inequalities, $`379/400<1`$, the back-edge comparison and the scalar root
$`97/100`$ of the self-loop variant). [`Example.lean`](../StochasticLabelSetting/Example.lean) builds a
`ValueCertificate` for the $`2\times2`$ matrix with uniform mixtures and proves the saddle
inequalities against every mixed reply (`example_exact_value`). The three-state game itself, and
the verification that it satisfies the criterion, are not formalized.

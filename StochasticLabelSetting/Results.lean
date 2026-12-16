import StochasticLabelSetting.PathwiseSaddle
import StochasticLabelSetting.Example

/-!
# Headline results

Each theorem below restates a result of the development with its type written
out in full; the proof is the internal theorem of the same content.

Setting. `X` is a finite type of nonterminal states, and `none : Option X` is the
absorbing terminal state. `StochasticGame X` (file `StochasticGame.lean`) is a
finite simultaneous zero-sum game: at each `x : X` Min and Max have finite
nonempty action sets, every joint action has a strictly positive cost and a
probability distribution on `Option X` over successors, and the self-loop
probability is `< 1`. `LabelSettingCriterion g` is the bundle of hypotheses of the
criterion: a fallback graph reaching the terminal from every state, deterministic
fallback actions with cost bounds, and the strict support-margin inequality for
every row, every support element and every column.

A policy (`MinHistoryPolicy`, `MaxHistoryPolicy`) assigns to every history `h : H`
and state `x` a full-simplex mixture over the player's actions at `x`; `advance`
updates the history from the current history, the joint action and the successor.
-/

namespace MixedLabelSetting

open MeasureTheory

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Type*}

/-- **Expected total cost on infinite trajectories equals the recursive payoff.**
For every history-dependent pair of policies `σ`, `τ`, every history update, every
initial history `h` and initial state `y` (`none` is the terminal), the Lebesgue
integral, over the trajectory measure on infinite sequences of
(state, joint action, successor), of the possibly infinite sum of stage costs equals
`totalCost`, the supremum over horizons `n` of the expected `n`-step cost. -/
theorem main_pathPayoff_eq_totalCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (y : Option X) :
    (∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ τ advance h y) =
      ⨆ n : ℕ, ENNReal.ofReal (g.horizonCost σ τ advance n h y) :=
  g.pathPayoff_eq_totalCost σ τ advance h y

/-- **Bucket label setting and stationary saddle point.**
Let `g` be a finite simultaneous stochastic shortest-path game satisfying the
label-setting criterion `C`. Then there are a bucket width `η > 0`, a number of
bucket updates `n`, and *stationary* mixed strategies `σ` (Min) and `τ` (Max)
(their mixtures do not depend on the history) such that the bucket run
`g.bucketRun η n` has settled every state, has terminal label `0`, has nonnegative
labels `U`, and, for every initial history and state, every history-dependent
opposing policy `τ'` of Max and `σ'` of Min,

* `J(σ, τ') ≤ U y`, and
* `U y ≤ J(σ', τ)`,

where `J` is the expected total cost on infinite trajectories (a value in
`[0, ∞]`). -/
theorem main_bucket_run_pathwise_stationary_saddle
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (η : ℝ) (n : ℕ)
      (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H),
      0 < η ∧
        (g.bucketRun η n).settled = Finset.univ ∧
        (g.bucketRun η n).label none = 0 ∧
        (∀ y, 0 ≤ (g.bucketRun η n).label y) ∧
        (∀ (τ' : MaxHistoryPolicy g H) (h : H) (y : Option X),
          (∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ τ' advance h y) ≤
            ENNReal.ofReal ((g.bucketRun η n).label y)) ∧
        (∀ (σ' : MinHistoryPolicy g H) (h : H) (y : Option X),
          ENNReal.ofReal ((g.bucketRun η n).label y) ≤
            ∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ' τ advance h y) ∧
        (∀ (h₁ h₂ : H) (x : X), σ h₁ x = σ h₂ x) ∧
        (∀ (h₁ h₂ : H) (x : X), τ h₁ x = τ h₂ x) :=
  C.bucket_run_pathwise_stationary_saddle advance

/-- **The local `2 × 2` game of the cyclic example.** With the matrix
`M = [[53/50, 167/200], [167/200, 53/50]]` (rows: Min, columns: Max), the uniform
mixture of Min gets at most `379/400` against every mixed column strategy, and the
uniform mixture of Max gets at least `379/400` against every mixed row strategy; so
the value is `379/400`. Only this local matrix game is formalized, not the whole
three-state game around it. -/
theorem main_example_exact_value (σ τ : Mix (Fin 2)) :
    expected exampleMatrix uniformTwo τ ≤ 379 / 400 ∧
      379 / 400 ≤ expected exampleMatrix σ uniformTwo :=
  example_exact_value σ τ

end MixedLabelSetting

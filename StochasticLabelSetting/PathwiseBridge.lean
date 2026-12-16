import StochasticLabelSetting.Value
/-!
Monotone convergence for nonnegative path costs. The second theorem is an
interface: a path measure with the stated finite-horizon laws represents the
recursive infinite-horizon payoff exactly. Construction of that path measure
from arbitrary history-dependent policies is a separate task.
-/

namespace MixedLabelSetting

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem pathwise_lintegral_eq_sup_horizons
    (μ : Measure Ω) (c : ℕ → Ω → ENNReal)
    (hc : ∀ k, Measurable (c k)) :
    (∫⁻ ω, (⨆ n : ℕ, ∑ k ∈ Finset.range n, c k ω) ∂μ) =
      ⨆ n : ℕ, ∫⁻ ω, (∑ k ∈ Finset.range n, c k ω) ∂μ := by
  have hmeas (n : ℕ) :
      Measurable (fun ω => ∑ k ∈ Finset.range n, c k ω) := by
    fun_prop (disch := assumption)
  have hmono : Monotone (fun n : ℕ =>
      fun ω : Ω => ∑ k ∈ Finset.range n, c k ω) := by
    intro m n hmn ω
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hmn) (by intro k _ _; exact bot_le)
  exact lintegral_iSup hmeas hmono

variable {X H : Type*} [Fintype X] [DecidableEq X]

theorem StochasticGame.totalCost_eq_pathwise
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (y : Option X)
    (μ : Measure Ω) (c : ℕ → Ω → ENNReal)
    (hc : ∀ k, Measurable (c k))
    (hlaw : ∀ n,
      (∫⁻ ω, (∑ k ∈ Finset.range n, c k ω) ∂μ) =
        ENNReal.ofReal (g.horizonCost σ τ advance n h y)) :
    (∫⁻ ω, (⨆ n : ℕ, ∑ k ∈ Finset.range n, c k ω) ∂μ) =
      g.totalCost σ τ advance h y := by
  rw [pathwise_lintegral_eq_sup_horizons μ c hc]
  simp_rw [hlaw]
  rfl

end MixedLabelSetting

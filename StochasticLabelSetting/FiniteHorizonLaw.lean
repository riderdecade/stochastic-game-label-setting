import StochasticLabelSetting.PrefixSplit
import StochasticLabelSetting.FinitePrefixIntegral
namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

theorem StochasticGame.stepWeightedShiftedHorizon (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (n : ℕ)
    (h : H) (y : Option X) (c : ℝ) :
    (∑ s : GameStep g,
      g.stepWeight σ τ h y s *
        (c + g.stepCostReal s +
          g.horizonCost σ τ advance n
            (g.advanceStep advance (h, y) s).1
            (g.advanceStep advance (h, y) s).2)) =
      c + g.horizonCost σ τ advance (n + 1) h y := by
  classical
  calc
    _ = c * (∑ s : GameStep g, g.stepWeight σ τ h y s) +
        ∑ s : GameStep g,
          g.stepWeight σ τ h y s *
            (g.stepCostReal s +
              g.horizonCost σ τ advance n
                (g.advanceStep advance (h, y) s).1
                (g.advanceStep advance (h, y) s).2) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  apply Finset.sum_congr rfl
                  intro s _
                  ring
    _ = _ := by rw [g.stepWeight_sum_one, g.stepWeightedHorizon]; ring

theorem StochasticGame.stepWeightedShiftedHorizonENNReal (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (n : ℕ)
    (h : H) (y : Option X) (c : ℝ) (hc : 0 ≤ c) :
    (∑ s : GameStep g,
      ENNReal.ofReal (g.stepWeight σ τ h y s) *
        ENNReal.ofReal
          (c + g.stepCostReal s +
            g.horizonCost σ τ advance n
              (g.advanceStep advance (h, y) s).1
              (g.advanceStep advance (h, y) s).2)) =
      ENNReal.ofReal
        (c + g.horizonCost σ τ advance (n + 1) h y) := by
  classical
  have hnonneg (s : GameStep g) :
      0 ≤ g.stepWeight σ τ h y s *
        (c + g.stepCostReal s +
          g.horizonCost σ τ advance n
            (g.advanceStep advance (h, y) s).1
            (g.advanceStep advance (h, y) s).2) := by
    apply mul_nonneg (g.stepWeight_nonneg σ τ h y s)
    exact add_nonneg (add_nonneg hc (g.stepCostReal_nonneg s))
      (g.horizonCost_nonneg σ τ advance n _ _)
  calc
    _ = ∑ s : GameStep g,
        ENNReal.ofReal
          (g.stepWeight σ τ h y s *
            (c + g.stepCostReal s +
              g.horizonCost σ τ advance n
                (g.advanceStep advance (h, y) s).1
                (g.advanceStep advance (h, y) s).2)) := by
                  apply Finset.sum_congr rfl
                  intro s _
                  rw [ENNReal.ofReal_mul (g.stepWeight_nonneg σ τ h y s)]
    _ = ENNReal.ofReal
          (∑ s : GameStep g,
            g.stepWeight σ τ h y s *
              (c + g.stepCostReal s +
                g.horizonCost σ τ advance n
                  (g.advanceStep advance (h, y) s).1
                  (g.advanceStep advance (h, y) s).2)) := by
                    exact (ENNReal.ofReal_sum_of_nonneg
                      (fun s _ => hnonneg s)).symm
    _ = _ := congrArg ENNReal.ofReal
      (g.stepWeightedShiftedHorizon σ τ advance n h y c)

theorem StochasticGame.prefixHorizonInvariant (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X) :
    ∀ n m : ℕ,
      (∑ w : ((i : Finset.Iic n) → GameStep g),
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)) {w} *
          ENNReal.ofReal
            (g.prefixCostReal n w +
              g.horizonCost σ τ advance m
                (g.afterPrefix advance h₀ y₀ n w).1
                (g.afterPrefix advance h₀ y₀ n w).2)) =
        ENNReal.ofReal (g.horizonCost σ τ advance (n + m + 1) h₀ y₀) := by
  classical
  intro n
  induction n with
  | zero =>
      intro m
      let F : ((i : Finset.Iic 0) → GameStep g) → ENNReal := fun w =>
        ENNReal.ofReal
          (g.prefixCostReal 0 w +
            g.horizonCost σ τ advance m
              (g.afterPrefix advance h₀ y₀ 0 w).1
              (g.afterPrefix advance h₀ y₀ 0 w).2)
      change (∑ w, ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe 0)) {w} * F w) = _
      simp_rw [mul_comm _ (F _)]
      rw [← g.pathMeasure_prefix_lintegral σ τ advance h₀ y₀ 0 F]
      have hpath := g.pathMeasure_one_step_continuation
        σ τ advance h₀ y₀ m
      convert hpath using 1
      · apply MeasureTheory.lintegral_congr
        intro ω
        simp [F, StochasticGame.prefixCostReal,
          StochasticGame.afterPrefix]
      · simp
  | succ n ih =>
      intro m
      rw [g.pathMeasure_prefix_sum_succ σ τ advance h₀ y₀ n]
      conv_rhs => arg 1; rw [show n + 1 + m + 1 = n + (m + 1) + 1 by omega]
      rw [← ih (m + 1)]
      apply Finset.sum_congr rfl
      intro v _
      simp_rw [g.prefixCostReal_split_succ n v,
        g.afterPrefix_split_succ advance h₀ y₀ n v]
      let hy := g.afterPrefix advance h₀ y₀ n v
      let c := g.prefixCostReal n v
      let mass := ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe n)) {v}
      change (∑ s, (ENNReal.ofReal (g.stepWeight σ τ hy.1 hy.2 s) * mass) *
        ENNReal.ofReal
          (c + g.stepCostReal s +
            g.horizonCost σ τ advance m
              (g.advanceStep advance hy s).1
              (g.advanceStep advance hy s).2)) =
        mass * ENNReal.ofReal
          (c + g.horizonCost σ τ advance (m + 1) hy.1 hy.2)
      calc
        _ = mass * (∑ s,
            ENNReal.ofReal (g.stepWeight σ τ hy.1 hy.2 s) *
              ENNReal.ofReal
                (c + g.stepCostReal s +
                  g.horizonCost σ τ advance m
                    (g.advanceStep advance hy s).1
                    (g.advanceStep advance hy s).2)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro s _
              ring
        _ = _ := by
          rw [g.stepWeightedShiftedHorizonENNReal σ τ advance m hy.1 hy.2 c
            (g.prefixCostReal_nonneg n v)]

theorem StochasticGame.pathMeasure_finite_horizon_law (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) :
    (∫⁻ ω, (∑ k ∈ Finset.range n, g.pathStepCost (ω k))
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ENNReal.ofReal (g.horizonCost σ τ advance n h₀ y₀) := by
  classical
  cases n with
  | zero => simp [StochasticGame.horizonCost]
  | succ n =>
      let F : ((i : Finset.Iic n) → GameStep g) → ENNReal :=
        fun w => ENNReal.ofReal (g.prefixCostReal n w)
      calc
        (∫⁻ ω, (∑ k ∈ Finset.range (n + 1), g.pathStepCost (ω k))
          ∂g.pathMeasure σ τ advance h₀ y₀) =
          ∫⁻ ω, F (Preorder.frestrictLe n ω)
            ∂g.pathMeasure σ τ advance h₀ y₀ := by
              apply MeasureTheory.lintegral_congr
              intro ω
              unfold F StochasticGame.prefixCostReal
              rw [← Fin.sum_univ_eq_sum_range]
              simp_rw [g.pathStepCost_eq_ofReal]
              rw [← ENNReal.ofReal_sum_of_nonneg
                (fun k _ => g.stepCostReal_nonneg (ω k.val))]
              rfl
        _ = ∑ w, F w *
            ((g.pathMeasure σ τ advance h₀ y₀).map
              (Preorder.frestrictLe n)) {w} :=
                g.pathMeasure_prefix_lintegral σ τ advance h₀ y₀ n F
        _ = ∑ w, ((g.pathMeasure σ τ advance h₀ y₀).map
              (Preorder.frestrictLe n)) {w} *
            ENNReal.ofReal
              (g.prefixCostReal n w +
                g.horizonCost σ τ advance 0
                  (g.afterPrefix advance h₀ y₀ n w).1
                  (g.afterPrefix advance h₀ y₀ n w).2) := by
              apply Finset.sum_congr rfl
              intro w _
              simp [F, StochasticGame.horizonCost, mul_comm]
        _ = ENNReal.ofReal
            (g.horizonCost σ τ advance (n + 0 + 1) h₀ y₀) :=
              g.prefixHorizonInvariant σ τ advance h₀ y₀ n 0
        _ = _ := by simp

theorem StochasticGame.pathMeasure_totalCost_eq_totalCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X) :
    (∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ τ advance h₀ y₀) =
      g.totalCost σ τ advance h₀ y₀ := by
  change (∫⁻ ω, (⨆ n : ℕ,
      ∑ k ∈ Finset.range n, g.pathStepCost (ω k))
      ∂g.pathMeasure σ τ advance h₀ y₀) = _
  exact g.totalCost_eq_pathwise σ τ advance h₀ y₀
    (g.pathMeasure σ τ advance h₀ y₀)
    (fun k ω => g.pathStepCost (ω k))
    g.pathStepCost_measurable
    (g.pathMeasure_finite_horizon_law σ τ advance h₀ y₀)

end MixedLabelSetting

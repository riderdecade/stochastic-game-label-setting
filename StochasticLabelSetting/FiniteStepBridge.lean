import StochasticLabelSetting.PathMeasure
/-!
Finite algebraic bridge between the action/successor step law and the
recursive expected costs of the history-dependent stochastic game.
-/

namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

noncomputable def StochasticGame.stepCostReal (g : StochasticGame X) :
    GameStep g → ℝ
  | none => 0
  | some ⟨x, a, b, _⟩ => g.cost x a b

omit [DecidableEq X] in
theorem StochasticGame.stepCostReal_nonneg (g : StochasticGame X)
    (s : GameStep g) : 0 ≤ g.stepCostReal s := by
  cases s with
  | none => simp [StochasticGame.stepCostReal]
  | some s =>
      rcases s with ⟨x, a, b, z⟩
      exact le_of_lt (g.cost_pos x a b)

omit [DecidableEq X] in
theorem StochasticGame.pathStepCost_eq_ofReal (g : StochasticGame X)
    (s : GameStep g) :
    g.pathStepCost s = ENNReal.ofReal (g.stepCostReal s) := by
  cases s with
  | none => simp [StochasticGame.pathStepCost, StochasticGame.stepCostReal]
  | some s =>
      rcases s with ⟨x, a, b, z⟩
      rfl

theorem StochasticGame.stepMeasure_lintegral_ofReal (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) (F : GameStep g → ℝ)
    (hF : ∀ s, 0 ≤ F s) :
    (∫⁻ s, ENNReal.ofReal (F s) ∂g.stepMeasure σ τ h y) =
      ENNReal.ofReal (∑ s : GameStep g,
        g.stepWeight σ τ h y s * F s) := by
  classical
  rw [MeasureTheory.lintegral_fintype]
  simp_rw [g.stepMeasure_singleton σ τ h y]
  symm
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ =>
    mul_nonneg (g.stepWeight_nonneg σ τ h y s) (hF s))]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (g.stepWeight σ τ h y s) (F s),
    ENNReal.ofReal_mul (hF s)]

theorem StochasticGame.stepWeightedStage (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (x : X) :
    (∑ s : GameStep g,
      g.stepWeight σ τ h (some x) s * g.stepCostReal s) =
      g.expectedStageCost σ τ h x := by
  classical
  simp only [Fintype.sum_option, Fintype.sum_sigma,
    StochasticGame.stepWeight, StochasticGame.stepCostReal, mul_zero,
    zero_add]
  rw [Fintype.sum_eq_single x]
  · simp only [ite_true, Fintype.sum_prod_type]
    unfold StochasticGame.expectedStageCost
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    calc
      (∑ z, (σ h x).prob a * (τ h x).prob b *
          g.transition x a b z * g.cost x a b) =
          ((σ h x).prob a * (τ h x).prob b * g.cost x a b) *
            ∑ z, g.transition x a b z := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro z _
              ring
      _ = _ := by rw [g.transition_total]; ring
  · intro x' hne
    have hn : (some x : Option X) ≠ some x' := by
      intro heq
      exact hne (Option.some.inj heq).symm
    simp [hn]

theorem StochasticGame.stepWeightedFuture (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F : H → Option X → ℝ)
    (h : H) (x : X) :
    (∑ s : GameStep g,
      g.stepWeight σ τ h (some x) s *
        F (g.advanceStep advance (h, some x) s).1
          (g.advanceStep advance (h, some x) s).2) =
      g.nextExpectation σ τ advance F h x := by
  classical
  simp only [Fintype.sum_option, Fintype.sum_sigma,
    StochasticGame.stepWeight, Option.some_ne_none,
    ↓reduceIte, zero_mul, zero_add]
  rw [Fintype.sum_eq_single x]
  · simp only [ite_true, Fintype.sum_prod_type]
    unfold StochasticGame.nextExpectation
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp [StochasticGame.advanceStep]
    ring
  · intro x' hne
    have hn : (some x : Option X) ≠ some x' := by
      intro heq
      exact hne (Option.some.inj heq).symm
    simp [hn]

theorem StochasticGame.stepWeightedHorizon (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (n : ℕ) (h : H) (y : Option X) :
    (∑ s : GameStep g,
      g.stepWeight σ τ h y s *
        (g.stepCostReal s +
          g.horizonCost σ τ advance n
            (g.advanceStep advance (h, y) s).1
            (g.advanceStep advance (h, y) s).2)) =
      g.horizonCost σ τ advance (n + 1) h y := by
  classical
  cases y with
  | none =>
      cases n <;>
        simp [StochasticGame.stepWeight, StochasticGame.stepCostReal,
          StochasticGame.advanceStep, StochasticGame.horizonCost]
  | some x =>
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, g.stepWeightedStage σ τ h x,
        g.stepWeightedFuture σ τ advance
          (g.horizonCost σ τ advance n) h x]
      rfl

end MixedLabelSetting

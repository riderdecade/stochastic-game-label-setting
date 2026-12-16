import StochasticLabelSetting.PathInitialLaw
import StochasticLabelSetting.FiniteStepBridge
namespace MixedLabelSetting

open MeasureTheory

variable {X H : Type*} [Fintype X] [DecidableEq X]

theorem StochasticGame.pathMeasure_prefix_singleton_zero (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (w : (i : Finset.Iic 0) → GameStep g) :
    (g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe 0) {w} =
      ENNReal.ofReal (g.stepWeight σ τ h₀ y₀ (w ⟨0, by simp⟩)) := by
  have hevent : (Preorder.frestrictLe 0 :
      (ℕ → GameStep g) → ((i : Finset.Iic 0) → GameStep g)) ⁻¹' {w} =
      (fun ω : ℕ → GameStep g => ω 0) ⁻¹' {w ⟨0, by simp⟩} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact congrFun h ⟨0, by simp⟩
    · intro h
      funext i
      have hi : i = ⟨0, by simp⟩ := Subtype.ext
        (Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property))
      simpa [hi] using h
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w),
    hevent, ← Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_singleton (w ⟨0, by simp⟩)),
    g.pathMeasure_initial_marginal σ τ advance h₀ y₀,
    g.stepMeasure_singleton]

theorem StochasticGame.pathMeasure_joint_singleton (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) (w : (i : Finset.Iic n) → GameStep g) (s : GameStep g) :
    (g.pathMeasure σ τ advance h₀ y₀).map
        (fun ω => (Preorder.frestrictLe n ω, ω (n + 1)))
        ({w} ×ˢ {s}) =
      ENNReal.ofReal (g.stepWeight σ τ
        (g.afterPrefix advance h₀ y₀ n w).1
        (g.afterPrefix advance h₀ y₀ n w).2 s) *
      ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe n)) {w} := by
  unfold StochasticGame.pathMeasure
  rw [← ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
  rw [Measure.compProd_apply_prod (measurableSet_singleton w)
    (measurableSet_singleton s)]
  rw [lintegral_singleton]
  change (g.stepMeasure σ τ
      (g.afterPrefix advance h₀ y₀ n w).1
      (g.afterPrefix advance h₀ y₀ n w).2) {s} * _ = _
  rw [g.stepMeasure_singleton]

theorem StochasticGame.pathMeasure_prefix_singleton_succ (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) (w : (i : Finset.Iic (n + 1)) → GameStep g) :
    (g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe (n + 1)) {w} =
      ENNReal.ofReal (g.stepWeight σ τ
        (g.afterPrefix advance h₀ y₀ n
          (fun i => w ⟨i.val, by
            exact Finset.mem_Iic.mpr
              (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩)).1
        (g.afterPrefix advance h₀ y₀ n
          (fun i => w ⟨i.val, by
            exact Finset.mem_Iic.mpr
              (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩)).2
        (w ⟨n + 1, by simp⟩)) *
      ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe n))
        {fun i => w ⟨i.val, by
          exact Finset.mem_Iic.mpr
            (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩} := by
  let v : (i : Finset.Iic n) → GameStep g := fun i => w ⟨i.val,
    Finset.mem_Iic.mpr
      (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩
  let s : GameStep g := w ⟨n + 1, by simp⟩
  have hevent : (Preorder.frestrictLe (n + 1) :
      (ℕ → GameStep g) → ((i : Finset.Iic (n + 1)) → GameStep g)) ⁻¹' {w} =
      (fun ω : ℕ → GameStep g => (Preorder.frestrictLe n ω, ω (n + 1))) ⁻¹'
        ({v} ×ˢ {s}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_singleton_iff]
    constructor
    · intro hw
      constructor
      · funext i
        exact congrFun hw ⟨i.val, Finset.mem_Iic.mpr
          (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩
      · exact congrFun hw ⟨n + 1, by simp⟩
    · rintro ⟨hv, hs⟩
      funext i
      by_cases hi : i.val ≤ n
      · exact congrFun hv ⟨i.val, Finset.mem_Iic.mpr hi⟩
      · have hieq : i.val = n + 1 := by
          have hle := Finset.mem_Iic.mp i.property
          omega
        have hi' : i = ⟨n + 1, by simp⟩ := Subtype.ext hieq
        simpa [hi', s] using hs
  calc
    _ = (g.pathMeasure σ τ advance h₀ y₀).map
        (fun ω => (Preorder.frestrictLe n ω, ω (n + 1)))
        ({v} ×ˢ {s}) := by
          rw [Measure.map_apply (by fun_prop) (measurableSet_singleton w),
            Measure.map_apply (by fun_prop)
              ((measurableSet_singleton v).prod (measurableSet_singleton s)), hevent]
    _ = _ := g.pathMeasure_joint_singleton σ τ advance h₀ y₀ n v s

theorem StochasticGame.pathMeasure_one_step_cost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X) :
    (∫⁻ ω, g.pathStepCost (ω 0) ∂g.pathMeasure σ τ advance h₀ y₀) =
      ENNReal.ofReal (g.horizonCost σ τ advance 1 h₀ y₀) := by
  rw [← lintegral_map (measurable_of_countable g.pathStepCost)
    (measurable_pi_apply 0)]
  rw [g.pathMeasure_initial_marginal σ τ advance h₀ y₀]
  simp_rw [g.pathStepCost_eq_ofReal]
  rw [g.stepMeasure_lintegral_ofReal σ τ h₀ y₀ g.stepCostReal
    g.stepCostReal_nonneg]
  cases y₀ with
  | none => simp [StochasticGame.horizonCost, StochasticGame.stepWeight,
      StochasticGame.stepCostReal]
  | some x =>
      rw [g.stepWeightedStage σ τ h₀ x]
      simp [StochasticGame.horizonCost, StochasticGame.nextExpectation]

theorem StochasticGame.pathMeasure_one_step_continuation (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (m : ℕ) :
    (∫⁻ ω, ENNReal.ofReal
      (g.stepCostReal (ω 0) +
        g.horizonCost σ τ advance m
          (g.advanceStep advance (h₀, y₀) (ω 0)).1
          (g.advanceStep advance (h₀, y₀) (ω 0)).2)
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ENNReal.ofReal (g.horizonCost σ τ advance (m + 1) h₀ y₀) := by
  let F : GameStep g → ℝ := fun s =>
    g.stepCostReal s +
      g.horizonCost σ τ advance m
        (g.advanceStep advance (h₀, y₀) s).1
        (g.advanceStep advance (h₀, y₀) s).2
  have hF : ∀ s, 0 ≤ F s := by
    intro s
    exact add_nonneg (g.stepCostReal_nonneg s)
      (g.horizonCost_nonneg σ τ advance m _ _)
  change (∫⁻ ω, ENNReal.ofReal (F (ω 0))
    ∂g.pathMeasure σ τ advance h₀ y₀) = _
  rw [← lintegral_map (measurable_of_countable (fun s => ENNReal.ofReal (F s)))
    (measurable_pi_apply 0)]
  rw [g.pathMeasure_initial_marginal σ τ advance h₀ y₀]
  rw [g.stepMeasure_lintegral_ofReal σ τ h₀ y₀ F hF]
  exact congrArg ENNReal.ofReal (g.stepWeightedHorizon σ τ advance m h₀ y₀)

theorem StochasticGame.stepKernel_lintegral_continuation (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n m : ℕ) (w : (i : Finset.Iic n) → GameStep g) :
    (∫⁻ s, ENNReal.ofReal
      (g.stepCostReal s +
        g.horizonCost σ τ advance m
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n w) s).1
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n w) s).2)
      ∂(g.stepKernel σ τ advance h₀ y₀ n) w) =
      ENNReal.ofReal (g.horizonCost σ τ advance (m + 1)
        (g.afterPrefix advance h₀ y₀ n w).1
        (g.afterPrefix advance h₀ y₀ n w).2) := by
  let hy := g.afterPrefix advance h₀ y₀ n w
  let F : GameStep g → ℝ := fun s =>
    g.stepCostReal s +
      g.horizonCost σ τ advance m
        (g.advanceStep advance hy s).1
        (g.advanceStep advance hy s).2
  have hF : ∀ s, 0 ≤ F s := by
    intro s
    exact add_nonneg (g.stepCostReal_nonneg s)
      (g.horizonCost_nonneg σ τ advance m _ _)
  change (∫⁻ s, ENNReal.ofReal (F s)
    ∂g.stepMeasure σ τ hy.1 hy.2) = _
  rw [g.stepMeasure_lintegral_ofReal σ τ hy.1 hy.2 F hF]
  exact congrArg ENNReal.ofReal
    (g.stepWeightedHorizon σ τ advance m hy.1 hy.2)

end MixedLabelSetting

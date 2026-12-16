import StochasticLabelSetting.FinitePathLaw
namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

theorem StochasticGame.pathMeasure_prefix_lintegral (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) (F : ((i : Finset.Iic n) → GameStep g) → ENNReal) :
    (∫⁻ ω, F (Preorder.frestrictLe n ω)
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ∑ w, F w *
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)) {w} := by
  classical
  calc
    _ = ∫⁻ w, F w ∂
        (g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n) := by
            rw [MeasureTheory.lintegral_map
              (measurable_of_countable F)
              (Preorder.measurable_frestrictLe n)]
    _ = _ := MeasureTheory.lintegral_fintype F

theorem StochasticGame.pathMeasure_prefix_integral (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) (F : ((i : Finset.Iic n) → GameStep g) → ℝ) :
    (∫ ω, F (Preorder.frestrictLe n ω)
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ∑ w,
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)).real {w} * F w := by
  classical
  haveI : MeasureTheory.IsProbabilityMeasure
      ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe n)) := by infer_instance
  calc
    _ = ∫ w, F w ∂
        (g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n) := by
            rw [MeasureTheory.integral_map
              (Preorder.measurable_frestrictLe n).aemeasurable
              (measurable_of_countable F).aestronglyMeasurable]
    _ = _ := by
      rw [MeasureTheory.integral_fintype (MeasureTheory.Integrable.of_finite)]
      simp only [smul_eq_mul]

theorem StochasticGame.pathMeasure_joint_lintegral (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ)
    (F : ((i : Finset.Iic n) → GameStep g) → GameStep g → ENNReal) :
    (∫⁻ ω, F (Preorder.frestrictLe n ω) (ω (n + 1))
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ∑ w, ∑ s,
        F w s *
          (ENNReal.ofReal (g.stepWeight σ τ
            (g.afterPrefix advance h₀ y₀ n w).1
            (g.afterPrefix advance h₀ y₀ n w).2 s) *
            ((g.pathMeasure σ τ advance h₀ y₀).map
              (Preorder.frestrictLe n)) {w}) := by
  classical
  let e : (ℕ → GameStep g) →
      (((i : Finset.Iic n) → GameStep g) × GameStep g) :=
    fun ω => (Preorder.frestrictLe n ω, ω (n + 1))
  calc
    _ = ∫⁻ p, F p.1 p.2 ∂
        (g.pathMeasure σ τ advance h₀ y₀).map e := by
          rw [MeasureTheory.lintegral_map
            (measurable_of_countable (fun p => F p.1 p.2))
            (by fun_prop : Measurable e)]
    _ = ∑ p, F p.1 p.2 *
          ((g.pathMeasure σ τ advance h₀ y₀).map e) {p} := by
            exact MeasureTheory.lintegral_fintype _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro s _
      have hset : ({(w, s)} : Set
          (((i : Finset.Iic n) → GameStep g) × GameStep g)) =
          {w} ×ˢ {s} := by
            ext p
            cases p
            simp
      change F w s *
        ((g.pathMeasure σ τ advance h₀ y₀).map e) {(w, s)} = _
      rw [hset, g.pathMeasure_joint_singleton σ τ advance h₀ y₀ n w s]

theorem StochasticGame.pathMeasure_joint_continuation (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n m : ℕ) :
    (∫⁻ ω, ENNReal.ofReal
      (g.stepCostReal (ω (n + 1)) +
        g.horizonCost σ τ advance m
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n
              (Preorder.frestrictLe n ω)) (ω (n + 1))).1
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n
              (Preorder.frestrictLe n ω)) (ω (n + 1))).2)
      ∂g.pathMeasure σ τ advance h₀ y₀) =
      ∑ w, ENNReal.ofReal
        (g.horizonCost σ τ advance (m + 1)
          (g.afterPrefix advance h₀ y₀ n w).1
          (g.afterPrefix advance h₀ y₀ n w).2) *
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)) {w} := by
  classical
  let G : ((i : Finset.Iic n) → GameStep g) → GameStep g → ENNReal :=
    fun w s => ENNReal.ofReal
      (g.stepCostReal s +
        g.horizonCost σ τ advance m
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n w) s).1
          (g.advanceStep advance
            (g.afterPrefix advance h₀ y₀ n w) s).2)
  change (∫⁻ ω, G (Preorder.frestrictLe n ω) (ω (n + 1))
    ∂g.pathMeasure σ τ advance h₀ y₀) = _
  rw [g.pathMeasure_joint_lintegral σ τ advance h₀ y₀ n G]
  dsimp [G]
  apply Finset.sum_congr rfl
  intro w _
  let hy := g.afterPrefix advance h₀ y₀ n w
  let F : GameStep g → ℝ := fun s =>
    g.stepCostReal s +
      g.horizonCost σ τ advance m
        (g.advanceStep advance hy s).1
        (g.advanceStep advance hy s).2
  calc
    (∑ s, ENNReal.ofReal (F s) *
      (ENNReal.ofReal (g.stepWeight σ τ hy.1 hy.2 s) *
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)) {w})) =
        (∑ s, ENNReal.ofReal (F s) *
          ENNReal.ofReal (g.stepWeight σ τ hy.1 hy.2 s)) *
        ((g.pathMeasure σ τ advance h₀ y₀).map
          (Preorder.frestrictLe n)) {w} := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro s _
            ring
    _ = _ := by
      congr 1
      have hstep := g.stepKernel_lintegral_continuation
        σ τ advance h₀ y₀ n m w
      change (∫⁻ s, ENNReal.ofReal (F s)
        ∂g.stepMeasure σ τ hy.1 hy.2) = _ at hstep
      rw [MeasureTheory.lintegral_fintype] at hstep
      simp_rw [g.stepMeasure_singleton σ τ hy.1 hy.2] at hstep
      exact hstep

end MixedLabelSetting

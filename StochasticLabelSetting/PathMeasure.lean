import StochasticLabelSetting.PathwiseBridge
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
Finite one-step laws for the simultaneous, history-dependent game.
`GameStep` records the realized joint action and successor, and `none` is
the absorbing terminal step. These laws are the kernels used to construct
the infinite trajectory measure.
-/

namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

abbrev GameStep (g : StochasticGame X) :=
  Option (Σ x : X, g.MinAction x × g.MaxAction x × Option X)

instance (g : StochasticGame X) : MeasurableSpace (GameStep g) := ⊤

noncomputable def StochasticGame.stepWeight (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) : GameStep g → ℝ
  | none => if y = none then 1 else 0
  | some ⟨x, a, b, z⟩ =>
      if y = some x then
        (σ h x).prob a * (τ h x).prob b * g.transition x a b z
      else 0

theorem StochasticGame.stepWeight_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) (s : GameStep g) :
    0 ≤ g.stepWeight σ τ h y s := by
  cases s with
  | none =>
      simp only [StochasticGame.stepWeight]
      split_ifs <;> norm_num
  | some s =>
      rcases s with ⟨x, a, b, z⟩
      simp only [StochasticGame.stepWeight]
      split_ifs
      · exact mul_nonneg
          (mul_nonneg ((σ h x).nonneg a) ((τ h x).nonneg b))
          (g.transition_nonneg x a b z)
      · exact le_refl 0

theorem StochasticGame.stepWeight_sum_one (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) :
    ∑ s : GameStep g, g.stepWeight σ τ h y s = 1 := by
  classical
  cases y with
  | none =>
      simp [StochasticGame.stepWeight]
  | some x =>
      simp only [Fintype.sum_option, StochasticGame.stepWeight]
      simp only [Option.some_ne_none, ↓reduceIte, zero_add]
      simp only [Fintype.sum_sigma]
      rw [Fintype.sum_eq_single x]
      · simp only [ite_true]
        simp_rw [Fintype.sum_prod_type]
        calc
          (∑ a, ∑ b, ∑ z,
              (σ h x).prob a * (τ h x).prob b *
                g.transition x a b z) =
              ∑ a, ∑ b, (σ h x).prob a * (τ h x).prob b := by
                apply Finset.sum_congr rfl
                intro a _
                apply Finset.sum_congr rfl
                intro b _
                rw [← Finset.mul_sum, g.transition_total, mul_one]
          _ = 1 := by
            simp_rw [← Finset.mul_sum, (τ h x).sum_one, mul_one]
            exact (σ h x).sum_one
      · intro x' hne
        have hn : (some x : Option X) ≠ some x' := by
          intro heq
          exact hne (Option.some.inj heq).symm
        simp [hn]

noncomputable def StochasticGame.stepPMF (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) : PMF (GameStep g) := by
  classical
  refine PMF.ofFintype
    (fun s => ENNReal.ofReal (g.stepWeight σ τ h y s)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun s _ => g.stepWeight_nonneg σ τ h y s)]
  rw [g.stepWeight_sum_one]
  norm_num

noncomputable def StochasticGame.stepMeasure (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) : MeasureTheory.Measure (GameStep g) :=
  (g.stepPMF σ τ h y).toMeasure

instance StochasticGame.stepMeasure_isProbability (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) :
    MeasureTheory.IsProbabilityMeasure (g.stepMeasure σ τ h y) := by
  unfold StochasticGame.stepMeasure
  infer_instance

theorem StochasticGame.stepMeasure_singleton (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (y : Option X) (s : GameStep g) :
    g.stepMeasure σ τ h y {s} =
      ENNReal.ofReal (g.stepWeight σ τ h y s) := by
  unfold StochasticGame.stepMeasure
  rw [(g.stepPMF σ τ h y).toMeasure_apply_singleton s (by measurability)]
  rfl

def StochasticGame.advanceStep (g : StochasticGame X)
    (advance : HistoryUpdate g H)
    (hy : H × Option X) (s : GameStep g) : H × Option X :=
  match hy.2, s with
  | some x, some ⟨x', a, b, z⟩ =>
      if x = x' then (advance hy.1 x' a b z, z) else hy
  | _, _ => hy

def StochasticGame.afterPrefix (g : StochasticGame X)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) :
    (n : ℕ) → ((i : Finset.Iic n) → GameStep g) → H × Option X
  | 0, w => g.advanceStep advance (h₀, y₀) (w ⟨0, by simp⟩)
  | n + 1, w =>
      g.advanceStep advance
        (g.afterPrefix advance h₀ y₀ n
          (fun i => w ⟨i.val,
            Finset.mem_Iic.mpr
              (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩))
        (w ⟨n + 1, by simp⟩)

noncomputable def StochasticGame.stepKernel (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) (n : ℕ) :
    ProbabilityTheory.Kernel ((i : Finset.Iic n) → GameStep g)
      (GameStep g) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun w =>
    let hy := g.afterPrefix advance h₀ y₀ n w
    g.stepMeasure σ τ hy.1 hy.2

instance StochasticGame.stepKernel_isMarkov (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel
      (g.stepKernel σ τ advance h₀ y₀ n) := by
  constructor
  intro w
  exact g.stepMeasure_isProbability σ τ
    (g.afterPrefix advance h₀ y₀ n w).1
    (g.afterPrefix advance h₀ y₀ n w).2

noncomputable def StochasticGame.pathMeasure (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) :
    MeasureTheory.Measure (ℕ → GameStep g) :=
  ProbabilityTheory.Kernel.trajMeasure
    (g.stepMeasure σ τ h₀ y₀)
    (g.stepKernel σ τ advance h₀ y₀)

instance StochasticGame.pathMeasure_isProbability (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) :
    MeasureTheory.IsProbabilityMeasure
      (g.pathMeasure σ τ advance h₀ y₀) := by
  unfold StochasticGame.pathMeasure
  infer_instance

noncomputable def StochasticGame.pathStepCost (g : StochasticGame X) :
    GameStep g → ENNReal
  | none => 0
  | some ⟨x, a, b, _⟩ => ENNReal.ofReal (g.cost x a b)

theorem StochasticGame.pathStepCost_measurable (g : StochasticGame X)
    (k : ℕ) :
    Measurable (fun ω : ℕ → GameStep g => g.pathStepCost (ω k)) := by
  have hcost : Measurable g.pathStepCost :=
    measurable_of_countable g.pathStepCost
  exact hcost.comp (measurable_pi_apply k)

noncomputable def StochasticGame.pathTotalCost (g : StochasticGame X)
    (ω : ℕ → GameStep g) : ENNReal :=
  ⨆ n : ℕ, ∑ k ∈ Finset.range n, g.pathStepCost (ω k)

theorem StochasticGame.pathMeasure_totalCost_eq_sup_horizons
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) :
    (∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ τ advance h₀ y₀) =
      ⨆ n : ℕ,
        ∫⁻ ω, (∑ k ∈ Finset.range n, g.pathStepCost (ω k))
          ∂g.pathMeasure σ τ advance h₀ y₀ := by
  exact pathwise_lintegral_eq_sup_horizons
    (g.pathMeasure σ τ advance h₀ y₀)
    (fun k ω => g.pathStepCost (ω k))
    g.pathStepCost_measurable

end MixedLabelSetting

import StochasticLabelSetting.PathMeasure
namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

theorem StochasticGame.pathMeasure_initial_marginal
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) :
    (g.pathMeasure σ τ advance h₀ y₀).map (fun ω => ω 0) =
      g.stepMeasure σ τ h₀ y₀ := by
  unfold StochasticGame.pathMeasure ProbabilityTheory.Kernel.trajMeasure
  rw [MeasureTheory.Measure.map_comp _ _ (by fun_prop)]
  have hk :
      (ProbabilityTheory.Kernel.traj
          (g.stepKernel σ τ advance h₀ y₀) 0).map
          (fun ω : ℕ → GameStep g => ω 0) =
        (ProbabilityTheory.Kernel.id :
          ProbabilityTheory.Kernel ((i : Finset.Iic 0) → GameStep g)
            ((i : Finset.Iic 0) → GameStep g)).map
          (fun w => w ⟨0, by simp⟩) := by
    calc
      _ = ((ProbabilityTheory.Kernel.traj
            (g.stepKernel σ τ advance h₀ y₀) 0).map
            (Preorder.frestrictLe (π := fun _ : ℕ => GameStep g) 0)).map
              (fun w => w ⟨0, by simp⟩) := by
                rw [← ProbabilityTheory.Kernel.map_comp_right _
                  (Preorder.measurable_frestrictLe 0) (measurable_pi_apply _)]
                rfl
      _ = _ := by
        rw [ProbabilityTheory.Kernel.traj_map_frestrictLe,
          ProbabilityTheory.Kernel.partialTraj_self]
  rw [hk]
  rw [ProbabilityTheory.Kernel.id_map (measurable_pi_apply _),
    MeasureTheory.Measure.deterministic_comp_eq_map]
  rw [MeasureTheory.Measure.map_map (measurable_pi_apply _)
    (MeasurableEquiv.piUnique _).symm.measurable]
  have hfunc :
      ((fun w : ((i : Finset.Iic 0) → GameStep g) => w ⟨0, by simp⟩) ∘
        (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => GameStep g)).symm) = id := by
    funext s
    rfl
  rw [hfunc, MeasureTheory.Measure.map_id]

end MixedLabelSetting

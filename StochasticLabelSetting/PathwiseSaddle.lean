import StochasticLabelSetting.FiniteHorizonLaw
/-!
The bucket label algorithm and stationary saddle theorem, stated for the
literal expected total cost on infinite action/successor trajectories.
The trajectory measure allows arbitrary history-dependent policies.
-/

namespace MixedLabelSetting

variable {X H : Type*} [Fintype X] [DecidableEq X]

noncomputable def StochasticGame.pathPayoff (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (y : Option X) : ENNReal :=
  ∫⁻ ω, g.pathTotalCost ω ∂g.pathMeasure σ τ advance h y

theorem StochasticGame.pathPayoff_eq_totalCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (y : Option X) :
    g.pathPayoff σ τ advance h y = g.totalCost σ τ advance h y :=
  g.pathMeasure_totalCost_eq_totalCost σ τ advance h y

theorem LabelSettingCriterion.bucket_run_pathwise_stationary_saddle
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (η : ℝ) (n : ℕ)
      (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H),
      0 < η ∧
        (g.bucketRun η n).settled = Finset.univ ∧
        (g.bucketRun η n).label none = 0 ∧
        (∀ y, 0 ≤ (g.bucketRun η n).label y) ∧
        (∀ (τ' : MaxHistoryPolicy g H) (h : H) (y : Option X),
          g.pathPayoff σ τ' advance h y ≤
            ENNReal.ofReal ((g.bucketRun η n).label y)) ∧
        (∀ (σ' : MinHistoryPolicy g H) (h : H) (y : Option X),
          ENNReal.ofReal ((g.bucketRun η n).label y) ≤
            g.pathPayoff σ' τ advance h y) ∧
        (∀ (h₁ h₂ : H) (x : X), σ h₁ x = σ h₂ x) ∧
        (∀ (h₁ h₂ : H) (x : X), τ h₁ x = τ h₂ x) := by
  obtain ⟨η, n, σ, τ, hη, hcomplete, hterminal, hnonneg,
      hmin, hmax, hstationaryMin, hstationaryMax⟩ :=
    C.bucket_run_stationary_saddle advance
  refine ⟨η, n, σ, τ, hη, hcomplete, hterminal, hnonneg,
    ?_, ?_, hstationaryMin, hstationaryMax⟩
  · intro τ' h y
    rw [g.pathPayoff_eq_totalCost]
    exact hmin τ' h y
  · intro σ' h y
    rw [g.pathPayoff_eq_totalCost]
    exact hmax σ' h y

end MixedLabelSetting

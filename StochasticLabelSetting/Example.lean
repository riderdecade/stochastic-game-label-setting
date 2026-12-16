import StochasticLabelSetting.FiniteGame
import StochasticLabelSetting.ExampleArithmetic
/-!
The exact 2-by-2 mixed local game at x after y and z have been settled.
Its value and full-simplex saddle inequalities are checked in Lean.
-/

namespace MixedLabelSetting

noncomputable def uniformTwo : Mix (Fin 2) where
  prob := fun _ => 1 / 2
  nonneg := by intro _; norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

noncomputable def exampleMatrix (a b : Fin 2) : ℝ :=
  if a = b then 53 / 50 else 167 / 200

noncomputable def exampleCert : ValueCertificate exampleMatrix where
  value := 379 / 400
  minMix := uniformTwo
  maxMix := uniformTwo
  min_bound := by
    intro b
    fin_cases b <;> norm_num [uniformTwo, exampleMatrix, Fin.sum_univ_two]
  max_bound := by
    intro a
    fin_cases a <;> norm_num [uniformTwo, exampleMatrix, Fin.sum_univ_two]

theorem example_exact_value (σ τ : Mix (Fin 2)) :
    expected exampleMatrix uniformTwo τ ≤ 379 / 400 ∧
      379 / 400 ≤ expected exampleMatrix σ uniformTwo := by
  exact ⟨exampleCert.upper exampleMatrix τ,
    exampleCert.lower exampleMatrix σ⟩

end MixedLabelSetting

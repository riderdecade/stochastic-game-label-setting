import StochasticLabelSetting.FiniteGame
/-!
The strict shifted-row inequality used when a new successor is settled.
It applies to every column separately, including a column whose transition
probability to the selected successor is zero.
-/

namespace MixedLabelSetting

theorem positive_new_row {Y : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y) (c ℓ q : ℝ) (p d U : Y → ℝ)
    (hprob : q + ∑ y, p y = 1)
    (hp : ∀ y, 0 ≤ p y)
    (hmargin :
      (∑ y ∈ Finset.univ.erase z, p y * d y) < c)
    (hother : ∀ y ≠ z, 0 < p y → ℓ ≤ U y + d y)
    (hz : ℓ ≤ U z) :
    0 < c + ∑ y, p y * U y - (1 - q) * ℓ := by
  let T : Finset Y := Finset.univ.erase z
  have hsplitP : (∑ y, p y) = (∑ y ∈ T, p y) + p z := by
    exact (Finset.sum_erase_add Finset.univ p (Finset.mem_univ z)).symm
  have hsplitU : (∑ y, p y * U y) =
      (∑ y ∈ T, p y * U y) + p z * U z := by
    exact (Finset.sum_erase_add Finset.univ (fun y => p y * U y)
      (Finset.mem_univ z)).symm
  have hgood : 0 ≤ ∑ y ∈ T, p y * (U y + d y - ℓ) := by
    apply Finset.sum_nonneg
    intro y hy
    have hyz : y ≠ z := Finset.ne_of_mem_erase hy
    by_cases hpos : 0 < p y
    · exact mul_nonneg (hp y) (by linarith [hother y hyz hpos])
    · have hzero : p y = 0 :=
        le_antisymm (le_of_not_gt hpos) (hp y)
      simp [hzero]
  have hselected : 0 ≤ p z * (U z - ℓ) :=
    mul_nonneg (hp z) (sub_nonneg.mpr hz)
  have hmass : 1 - q = (∑ y ∈ T, p y) + p z := by
    linarith [hprob, hsplitP]
  have hfactor : (∑ y ∈ T, p y * ℓ) = (∑ y ∈ T, p y) * ℓ := by
    rw [Finset.sum_mul]
  have hidentity :
      c + ∑ y, p y * U y - (1 - q) * ℓ =
        (c - ∑ y ∈ T, p y * d y) +
          (∑ y ∈ T, p y * (U y + d y - ℓ)) +
            p z * (U z - ℓ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplitU]
    rw [hfactor, hmass]
    ring
  rw [hidentity]
  linarith

end MixedLabelSetting

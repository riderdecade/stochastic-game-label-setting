import StochasticLabelSetting.Minimax
/-!
Existence and uniqueness of the restricted scalar root in the presence of
self-loops. The positive slope bound is the uniform bound on one minus
self-loop mass. FiniteGame certificates come from Minimax.lean.
-/

namespace MixedLabelSetting

variable {A B : Type*} [Fintype A] [Fintype B]

theorem finite_uniform_positive
    [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (hf : ∀ a b, 0 < f a b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, ε ≤ f a b := by
  classical
  obtain ⟨ab, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (A × B))
    (fun ab => f ab.1 ab.2) Finset.univ_nonempty
  exact ⟨f ab.1 ab.2, hf ab.1 ab.2,
    fun a b => hmin (a, b) (Finset.mem_univ _)⟩

noncomputable def shifted (M slope : A → B → ℝ) (u : ℝ) : A → B → ℝ :=
  fun a b => M a b - slope a b * u

theorem shifted_root_unique (M slope : A → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hslope : ∀ a b, ε ≤ slope a b)
    (u v : ℝ)
    (cu : ValueCertificate (shifted M slope u))
    (cv : ValueCertificate (shifted M slope v))
    (hu : cu.value = 0) (hv : cv.value = 0) : u = v := by
  have no_lt (x y : ℝ)
      (cx : ValueCertificate (shifted M slope x))
      (cy : ValueCertificate (shifted M slope y))
      (hx : cx.value = 0) (hy : cy.value = 0) : ¬x < y := by
    intro hxy
    have hpoint (a : A) (b : B) :
        shifted M slope y a b + ε * (y - x) ≤
          shifted M slope x a b := by
      have hprod := mul_nonneg (sub_nonneg.mpr (hslope a b))
        (le_of_lt (sub_pos.mpr hxy))
      dsimp [shifted]
      nlinarith
    have hcmp := expected_mono
      (fun a b => shifted M slope y a b + ε * (y - x))
      (shifted M slope x) cx.minMix cy.maxMix hpoint
    rw [expected_add_const] at hcmp
    have hupper := cx.upper (shifted M slope x) cy.maxMix
    have hlower := cy.lower (shifted M slope y) cx.minMix
    rw [hx] at hupper
    rw [hy] at hlower
    nlinarith [mul_pos hε (sub_pos.mpr hxy)]
  exact le_antisymm
    (le_of_not_gt (no_lt v u cv cu hv hu))
    (le_of_not_gt (no_lt u v cu cv hu hv))

theorem shifted_value_drop (M slope : A → B → ℝ) (ε : ℝ)
    (hslope : ∀ a b, ε ≤ slope a b)
    (u v : ℝ) (huv : u ≤ v)
    (cu : ValueCertificate (shifted M slope u))
    (cv : ValueCertificate (shifted M slope v)) :
    cv.value + ε * (v - u) ≤ cu.value := by
  have hpoint (a : A) (b : B) :
      shifted M slope v a b + ε * (v - u) ≤
        shifted M slope u a b := by
    have hprod := mul_nonneg (sub_nonneg.mpr (hslope a b))
      (sub_nonneg.mpr huv)
    dsimp [shifted]
    nlinarith
  have hcmp := expected_mono
    (fun a b => shifted M slope v a b + ε * (v - u))
    (shifted M slope u) cu.minMix cv.maxMix hpoint
  rw [expected_add_const] at hcmp
  have hupper := cu.upper (shifted M slope u) cv.maxMix
  have hlower := cv.lower (shifted M slope v) cu.minMix
  linarith

theorem shifted_value_upper_change (M slope : A → B → ℝ) (K : ℝ)
    (hslope : ∀ a b, slope a b ≤ K)
    (u v : ℝ) (huv : u ≤ v)
    (cu : ValueCertificate (shifted M slope u))
    (cv : ValueCertificate (shifted M slope v)) :
    cu.value ≤ cv.value + K * (v - u) := by
  have hpoint (a : A) (b : B) :
      shifted M slope u a b ≤
        shifted M slope v a b + K * (v - u) := by
    have hprod := mul_nonneg (sub_nonneg.mpr (hslope a b))
      (sub_nonneg.mpr huv)
    dsimp [shifted]
    nlinarith
  have hcmp := expected_mono (shifted M slope u)
    (fun a b => shifted M slope v a b + K * (v - u))
    cv.minMix cu.maxMix hpoint
  rw [expected_add_const] at hcmp
  have hlower := cu.lower (shifted M slope u) cv.minMix
  have hupper := cv.upper (shifted M slope v) cu.maxMix
  linarith

noncomputable def chosenShiftCert (M slope : A → B → ℝ)
    (hall : ∀ u : ℝ, Nonempty (ValueCertificate (shifted M slope u)))
    (u : ℝ) : ValueCertificate (shifted M slope u) :=
  Classical.choice (hall u)

noncomputable def shiftedGameValue (M slope : A → B → ℝ)
    (hall : ∀ u : ℝ, Nonempty (ValueCertificate (shifted M slope u)))
    (u : ℝ) : ℝ :=
  (chosenShiftCert M slope hall u).value

theorem shiftedGameValue_continuous (M slope : A → B → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hslope0 : ∀ a b, 0 ≤ slope a b)
    (hslopeK : ∀ a b, slope a b ≤ K)
    (hall : ∀ u : ℝ, Nonempty (ValueCertificate (shifted M slope u))) :
    Continuous (shiftedGameValue M slope hall) := by
  have hordered (u v : ℝ) (huv : u ≤ v) :
      dist (shiftedGameValue M slope hall u)
          (shiftedGameValue M slope hall v) ≤ K * dist u v := by
    let cu := chosenShiftCert M slope hall u
    let cv := chosenShiftCert M slope hall v
    have hdrop := shifted_value_drop M slope 0 hslope0 u v huv cu cv
    have hupper := shifted_value_upper_change M slope K hslopeK
      u v huv cu cv
    have hnonneg : 0 ≤ cu.value - cv.value := by linarith
    have hbound : cu.value - cv.value ≤ K * (v - u) := by linarith
    change dist cu.value cv.value ≤ K * dist u v
    rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg hnonneg, abs_of_nonpos (sub_nonpos.mpr huv)]
    nlinarith [hbound]
  have hLip : LipschitzWith ⟨K, hK⟩
      (shiftedGameValue M slope hall) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    change dist (shiftedGameValue M slope hall u)
        (shiftedGameValue M slope hall v) ≤ K * dist u v
    rcases le_total u v with huv | hvu
    · exact hordered u v huv
    · simpa only [dist_comm] using hordered v u hvu
  exact hLip.continuous

theorem shifted_root_exists_of_certificates (M slope : A → B → ℝ)
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K)
    (hslopeε : ∀ a b, ε ≤ slope a b)
    (hslopeK : ∀ a b, slope a b ≤ K)
    (hall : ∀ u : ℝ, Nonempty (ValueCertificate (shifted M slope u))) :
    ∃ root : ℝ, ∃ cert : ValueCertificate (shifted M slope root),
      cert.value = 0 := by
  let f := shiftedGameValue M slope hall
  let R : ℝ := (|f 0| + 1) / ε
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hRscale : ε * R = |f 0| + 1 := by
    dsimp [R]
    field_simp [ne_of_gt hε]
  have hright := shifted_value_drop M slope ε hslopeε
    0 R hRnonneg
    (chosenShiftCert M slope hall 0)
    (chosenShiftCert M slope hall R)
  have hleft := shifted_value_drop M slope ε hslopeε
    (-R) 0 (by linarith)
    (chosenShiftCert M slope hall (-R))
    (chosenShiftCert M slope hall 0)
  have hright0 : f R ≤ 0 := by
    change f R + ε * (R - 0) ≤ f 0 at hright
    have habs : f 0 ≤ |f 0| := le_abs_self (f 0)
    nlinarith
  have hleft0 : 0 ≤ f (-R) := by
    change f 0 + ε * (0 - -R) ≤ f (-R) at hleft
    have habs : -|f 0| ≤ f 0 := neg_abs_le (f 0)
    nlinarith
  have hfcont : Continuous f :=
    shiftedGameValue_continuous M slope K hK
      (fun a b => le_trans (le_of_lt hε) (hslopeε a b))
      hslopeK hall
  obtain ⟨root, hroot⟩ :=
    (intermediate_value_univ R (-R) hfcont)
      (show (0 : ℝ) ∈ Set.Icc (f R) (f (-R)) from
        ⟨hright0, hleft0⟩)
  exact ⟨root, chosenShiftCert M slope hall root, hroot⟩

theorem shifted_root_exists [Nonempty A] [Nonempty B]
    (M slope : A → B → ℝ)
    (ε K : ℝ) (hε : 0 < ε) (hK : 0 ≤ K)
    (hslopeε : ∀ a b, ε ≤ slope a b)
    (hslopeK : ∀ a b, slope a b ≤ K) :
    ∃ root : ℝ, ∃ cert : ValueCertificate (shifted M slope root),
      cert.value = 0 := by
  apply shifted_root_exists_of_certificates M slope ε K hε hK
    hslopeε hslopeK
  intro u
  exact finiteGameCertificate_nonempty (shifted M slope u)

theorem root_ge_of_nonnegative_value (M slope : A → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hslope : ∀ a b, ε ≤ slope a b)
    (test root : ℝ)
    (ctest : ValueCertificate (shifted M slope test))
    (croot : ValueCertificate (shifted M slope root))
    (htest : 0 ≤ ctest.value) (hroot : croot.value = 0) :
    test ≤ root := by
  by_contra h
  have hlt : root < test := lt_of_not_ge h
  have hdrop := shifted_value_drop M slope ε hslope
    root test (le_of_lt hlt) croot ctest
  rw [hroot] at hdrop
  nlinarith [mul_pos hε (sub_pos.mpr hlt)]

theorem root_le_of_nonpositive_value (M slope : A → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hslope : ∀ a b, ε ≤ slope a b)
    (test root : ℝ)
    (ctest : ValueCertificate (shifted M slope test))
    (croot : ValueCertificate (shifted M slope root))
    (htest : ctest.value ≤ 0) (hroot : croot.value = 0) :
    root ≤ test := by
  by_contra h
  have hlt : test < root := lt_of_not_ge h
  have hdrop := shifted_value_drop M slope ε hslope
    test root (le_of_lt hlt) ctest croot
  rw [hroot] at hdrop
  nlinarith [mul_pos hε (sub_pos.mpr hlt)]

theorem root_le_of_row_test (M slope : A → B → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hslope : ∀ a b, ε ≤ slope a b)
    (row : A) (test root : ℝ)
    (hrow : ∀ b, shifted M slope test row b ≤ 0)
    (ctest : ValueCertificate (shifted M slope test))
    (croot : ValueCertificate (shifted M slope root))
    (hroot : croot.value = 0) : root ≤ test := by
  have hsum :
      (∑ b, ctest.maxMix.prob b *
        shifted M slope test row b) ≤ 0 := by
    calc
      (∑ b, ctest.maxMix.prob b *
        shifted M slope test row b) ≤
          ∑ b, ctest.maxMix.prob b * 0 := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left (hrow b)
              (ctest.maxMix.nonneg b)
      _ = 0 := by simp
  have htest : ctest.value ≤ 0 :=
    le_trans (ctest.max_bound row) hsum
  exact root_le_of_nonpositive_value M slope ε hε hslope
    test root ctest croot htest hroot

end MixedLabelSetting

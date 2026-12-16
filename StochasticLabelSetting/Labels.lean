import StochasticLabelSetting.Margin
import StochasticLabelSetting.Loops
/-!
The matrix-game part of the label monotonicity induction. Old actions are
the left summand and actions newly admitted after settling a successor are
the right summand. A Max witness for the old restricted game still proves
a nonnegative lower bound if every new row has nonnegative shifted entries.
-/

namespace MixedLabelSetting

variable {Old New B : Type*}
  [Fintype Old] [Fintype New] [Fintype B]

noncomputable def appendedRows (old : Old → B → ℝ)
    (new : New → B → ℝ) : Old ⊕ New → B → ℝ :=
  Sum.elim old new

noncomputable def Mix.left {A C : Type*} [Fintype A] [Fintype C]
    (σ : Mix A) : Mix (A ⊕ C) where
  prob := Sum.elim σ.prob (fun _ => 0)
  nonneg := by
    intro row
    cases row with
    | inl a => exact σ.nonneg a
    | inr _ => exact le_refl 0
  sum_one := by
    rw [Fintype.sum_sum_type]
    simp [σ.sum_one]

theorem max_witness_survives (old : Old → B → ℝ)
    (new : New → B → ℝ) (oldCert : ValueCertificate old)
    (hvalue : 0 ≤ oldCert.value)
    (hnew : ∀ a b, 0 ≤ new a b) :
    ∀ row : Old ⊕ New,
      0 ≤ ∑ b, oldCert.maxMix.prob b * appendedRows old new row b := by
  intro row
  cases row with
  | inl a =>
      exact le_trans hvalue (oldCert.max_bound a)
  | inr a =>
      apply Finset.sum_nonneg
      intro b _
      exact mul_nonneg (oldCert.maxMix.nonneg b) (hnew a b)

theorem appended_value_nonnegative (old : Old → B → ℝ)
    (new : New → B → ℝ) (oldCert : ValueCertificate old)
    (fullCert : ValueCertificate (appendedRows old new))
    (hvalue : 0 ≤ oldCert.value)
    (hnew : ∀ a b, 0 ≤ new a b) :
    0 ≤ fullCert.value := by
  have hrows := max_witness_survives old new oldCert hvalue hnew
  have haverage :
      0 ≤ expected (appendedRows old new)
        fullCert.minMix oldCert.maxMix := by
    rw [expected_rows]
    apply Finset.sum_nonneg
    intro row _
    exact mul_nonneg (fullCert.minMix.nonneg row) (hrows row)
  exact le_trans haverage
    (fullCert.upper (appendedRows old new) oldCert.maxMix)

noncomputable def append_zero_certificate (old : Old → B → ℝ)
    (new : New → B → ℝ) (oldCert : ValueCertificate old)
    (hzero : oldCert.value = 0)
    (hnew : ∀ a b, 0 ≤ new a b) :
    ValueCertificate (appendedRows old new) where
  value := 0
  minMix := oldCert.minMix.left
  maxMix := oldCert.maxMix
  min_bound := by
    intro b
    have h := oldCert.min_bound b
    rw [hzero] at h
    simpa [Mix.left, appendedRows, Fintype.sum_sum_type] using h
  max_bound := by
    intro row
    exact max_witness_survives old new oldCert
      (le_of_eq hzero.symm) hnew row

theorem appended_full_bellman (old : Old → B → ℝ)
    (new : New → B → ℝ) (oldCert : ValueCertificate old)
    (hzero : oldCert.value = 0)
    (hnew : ∀ a b, 0 ≤ new a b) :
    ∃ fullCert : ValueCertificate (appendedRows old new),
      fullCert.value = 0 :=
  ⟨append_zero_certificate old new oldCert hzero hnew, rfl⟩

noncomputable def rowPartitionEquiv {A : Type*} (P : A → Prop) :
    A ≃ {a : A // P a} ⊕ {a : A // ¬P a} := by
  classical
  exact {
    toFun := fun a => if h : P a then Sum.inl ⟨a, h⟩ else Sum.inr ⟨a, h⟩
    invFun := Sum.elim Subtype.val Subtype.val
    left_inv := by
      intro a
      by_cases h : P a <;> simp [h]
    right_inv := by
      intro row
      cases row with
      | inl a => simp [a.property]
      | inr a => simp [a.property]
  }

theorem restricted_zero_extends {A : Type*} [Fintype A]
    (M : A → B → ℝ) (P : A → Prop) [DecidablePred P]
    (restrictedCert : ValueCertificate
      (fun a : {a : A // P a} => M a.val))
    (hzero : restrictedCert.value = 0)
    (hexcluded : ∀ a, ¬P a → ∀ b, 0 ≤ M a b) :
    ∃ fullCert : ValueCertificate M, fullCert.value = 0 := by
  classical
  let old : {a : A // P a} → B → ℝ := fun a b => M a.val b
  let new : {a : A // ¬P a} → B → ℝ := fun a b => M a.val b
  let e := rowPartitionEquiv P
  have hnew : ∀ a b, 0 ≤ new a b :=
    fun a b => hexcluded a.val a.property b
  have hmatrix :
      (fun a b => appendedRows old new (e a) b) = M := by
    funext a b
    by_cases h : P a <;>
      simp [e, rowPartitionEquiv, appendedRows, old, new, h]
  have hresult :
      ∃ cert : ValueCertificate
        (fun a b => appendedRows old new (e a) b),
        cert.value = 0 := by
    let cert := append_zero_certificate old new restrictedCert hzero hnew
    exact ⟨cert.reindex_rows (appendedRows old new) e, rfl⟩
  rw [hmatrix] at hresult
  exact hresult

theorem settlement_preserves_nonnegative_value
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y) (ℓ : ℝ) (old : Old → B → ℝ)
    (c q : New → B → ℝ) (p : New → B → Y → ℝ)
    (d : New → Y → ℝ) (U : Y → ℝ)
    (oldCert : ValueCertificate old)
    (fullCert : ValueCertificate
      (appendedRows old (fun a b =>
        c a b + ∑ y, p a b y * U y - (1 - q a b) * ℓ)))
    (hvalue : 0 ≤ oldCert.value)
    (hprob : ∀ a b, q a b + ∑ y, p a b y = 1)
    (hp : ∀ a b y, 0 ≤ p a b y)
    (hmargin : ∀ a b,
      (∑ y ∈ Finset.univ.erase z, p a b y * d a y) < c a b)
    (hother : ∀ a b y, y ≠ z → 0 < p a b y → ℓ ≤ U y + d a y)
    (hz : U z = ℓ) :
    0 ≤ fullCert.value := by
  apply appended_value_nonnegative old
    (fun a b => c a b + ∑ y, p a b y * U y - (1 - q a b) * ℓ)
    oldCert fullCert hvalue
  intro a b
  exact le_of_lt (positive_new_row z (c a b) ℓ (q a b)
    (p a b) (d a) U (hprob a b) (hp a b)
    (hmargin a b) (hother a b) (le_of_eq hz.symm))

theorem first_usable_rows_nonnegative_value
    {Y : Type*} [Fintype Y] [DecidableEq Y]
    (z : Y) (ℓ : ℝ)
    (c q : New → B → ℝ) (p : New → B → Y → ℝ)
    (d : New → Y → ℝ) (U : Y → ℝ)
    (cert : ValueCertificate
      (fun a b => c a b + ∑ y, p a b y * U y - (1 - q a b) * ℓ))
    (hprob : ∀ a b, q a b + ∑ y, p a b y = 1)
    (hp : ∀ a b y, 0 ≤ p a b y)
    (hmargin : ∀ a b,
      (∑ y ∈ Finset.univ.erase z, p a b y * d a y) < c a b)
    (hother : ∀ a b y, y ≠ z → 0 < p a b y → ℓ ≤ U y + d a y)
    (hz : U z = ℓ) :
    0 ≤ cert.value := by
  apply cert.nonneg_of_entries
  intro a b
  exact le_of_lt (positive_new_row z (c a b) ℓ (q a b)
    (p a b) (d a) U (hprob a b) (hp a b)
    (hmargin a b) (hother a b) (le_of_eq hz.symm))

end MixedLabelSetting

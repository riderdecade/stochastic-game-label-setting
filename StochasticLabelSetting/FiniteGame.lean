import Mathlib

/-!
Finite simultaneous zero-sum matrix-game certificates. Both players use
the full probability simplex. This module establishes the witness semantics
needed by the label-setting theorem, without assuming a minimax axiom.
-/

namespace MixedLabelSetting

structure Mix (α : Type*) [Fintype α] where
  prob : α → ℝ
  nonneg : ∀ a, 0 ≤ prob a
  sum_one : ∑ a, prob a = 1

theorem Mix.nonempty {α : Type*} [Fintype α]
    (σ : Mix α) : Nonempty α := by
  by_contra h
  have hsum : (∑ a, σ.prob a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact False.elim (h ⟨a⟩)
  linarith [σ.sum_one]

theorem Mix.exists_positive {α : Type*} [Fintype α]
    (σ : Mix α) : ∃ a, 0 < σ.prob a := by
  by_contra h
  have hzero : ∀ a, σ.prob a = 0 := by
    intro a
    have hnot : ¬0 < σ.prob a := by
      intro hp
      exact h ⟨a, hp⟩
    exact le_antisymm (le_of_not_gt hnot) (σ.nonneg a)
  have hsum : (∑ a, σ.prob a) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    exact hzero a
  linarith [σ.sum_one]

noncomputable def Mix.reindex {A C : Type*} [Fintype A] [Fintype C]
    (e : A ≃ C) (σ : Mix C) : Mix A where
  prob := fun a => σ.prob (e a)
  nonneg := fun a => σ.nonneg (e a)
  sum_one := by
    rw [Equiv.sum_comp e σ.prob]
    exact σ.sum_one

noncomputable def Mix.restrict {α : Type*} [Fintype α]
    (σ : Mix α) (P : α → Prop) [DecidablePred P]
    (hzero : ∀ a, ¬P a → σ.prob a = 0) : Mix {a : α // P a} where
  prob := fun a => σ.prob a.val
  nonneg := fun a => σ.nonneg a.val
  sum_one := by
    classical
    calc
      (∑ a : {a : α // P a}, σ.prob a.val) =
          ∑ a ∈ Finset.univ.filter P, σ.prob a := by
            symm
            apply Finset.sum_subtype
            intro a
            simp
      _ = ∑ a, σ.prob a := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro a _
            by_cases hp : P a
            · simp [hp]
            · simp [hp, hzero a hp]
      _ = 1 := σ.sum_one

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def expected (M : A → B → ℝ) (σ : Mix A) (τ : Mix B) : ℝ :=
  ∑ b, τ.prob b * ∑ a, σ.prob a * M a b

theorem expected_rows (M : A → B → ℝ) (σ : Mix A) (τ : Mix B) :
    expected M σ τ = ∑ a, σ.prob a * ∑ b, τ.prob b * M a b := by
  unfold expected
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem expected_mono (M N : A → B → ℝ) (σ : Mix A) (τ : Mix B)
    (h : ∀ a b, M a b ≤ N a b) :
    expected M σ τ ≤ expected N σ τ := by
  unfold expected
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ (τ.nonneg b)
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (h a b) (σ.nonneg a)

theorem expected_add_const (M : A → B → ℝ) (σ : Mix A) (τ : Mix B)
    (k : ℝ) :
    expected (fun a b => M a b + k) σ τ = expected M σ τ + k := by
  have hinner (b : B) :
      (∑ a, σ.prob a * (M a b + k)) =
        (∑ a, σ.prob a * M a b) + k := by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, σ.sum_one, one_mul]
  unfold expected
  simp_rw [hinner]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, τ.sum_one, one_mul]

structure ValueCertificate (M : A → B → ℝ) where
  value : ℝ
  minMix : Mix A
  maxMix : Mix B
  min_bound : ∀ b, (∑ a, minMix.prob a * M a b) ≤ value
  max_bound : ∀ a, value ≤ ∑ b, maxMix.prob b * M a b

theorem ValueCertificate.value_cast (M N : A → B → ℝ)
    (h : M = N) (cert : ValueCertificate M) :
    (Eq.mp (congrArg ValueCertificate h) cert).value = cert.value := by
  cases h
  rfl

noncomputable def ValueCertificate.reindex_rows
    {C : Type*} [Fintype C]
    (M : C → B → ℝ) (cert : ValueCertificate M)
    (e : A ≃ C) : ValueCertificate (fun a b => M (e a) b) where
  value := cert.value
  minMix := cert.minMix.reindex e
  maxMix := cert.maxMix
  min_bound := by
    intro b
    change (∑ a, cert.minMix.prob (e a) * M (e a) b) ≤ cert.value
    rw [Equiv.sum_comp e (fun c => cert.minMix.prob c * M c b)]
    exact cert.min_bound b
  max_bound := fun a => cert.max_bound (e a)

theorem ValueCertificate.upper (M : A → B → ℝ)
    (cert : ValueCertificate M) (τ : Mix B) :
    expected M cert.minMix τ ≤ cert.value := by
  unfold expected
  calc
    (∑ b, τ.prob b * ∑ a, cert.minMix.prob a * M a b) ≤
        ∑ b, τ.prob b * cert.value := by
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (cert.min_bound b) (τ.nonneg b)
    _ = cert.value := by rw [← Finset.sum_mul, τ.sum_one, one_mul]

theorem ValueCertificate.lower (M : A → B → ℝ)
    (cert : ValueCertificate M) (σ : Mix A) :
    cert.value ≤ expected M σ cert.maxMix := by
  rw [expected_rows]
  calc
    cert.value = ∑ a, σ.prob a * cert.value := by
      rw [← Finset.sum_mul, σ.sum_one, one_mul]
    _ ≤ ∑ a, σ.prob a * ∑ b, cert.maxMix.prob b * M a b := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (cert.max_bound a) (σ.nonneg a)

theorem ValueCertificate.unique (M : A → B → ℝ)
    (c d : ValueCertificate M) : c.value = d.value := by
  have hcd := c.upper M d.maxMix
  have hdc := d.lower M c.minMix
  have hdc' := d.upper M c.maxMix
  have hcd' := c.lower M d.minMix
  exact le_antisymm (le_trans hcd' hdc') (le_trans hdc hcd)

theorem ValueCertificate.value_le_of_pointwise
    (M N : A → B → ℝ)
    (cM : ValueCertificate M) (cN : ValueCertificate N)
    (h : ∀ a b, M a b ≤ N a b) :
    cM.value ≤ cN.value := by
  calc
    cM.value ≤ expected M cN.minMix cM.maxMix :=
      cM.lower M cN.minMix
    _ ≤ expected N cN.minMix cM.maxMix :=
      expected_mono M N cN.minMix cM.maxMix h
    _ ≤ cN.value := cN.upper N cM.maxMix

theorem ValueCertificate.nonneg_of_entries (M : A → B → ℝ)
    (cert : ValueCertificate M) (hM : ∀ a b, 0 ≤ M a b) :
    0 ≤ cert.value := by
  have hE : 0 ≤ expected M cert.minMix cert.maxMix := by
    unfold expected
    apply Finset.sum_nonneg
    intro b _
    apply mul_nonneg (cert.maxMix.nonneg b)
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (cert.minMix.nonneg a) (hM a b)
  exact le_trans hE (cert.upper M cert.maxMix)

theorem ValueCertificate.nonneg_of_max_test (M : A → B → ℝ)
    (cert : ValueCertificate M) (τ : Mix B)
    (hrows : ∀ a, 0 ≤ ∑ b, τ.prob b * M a b) :
    0 ≤ cert.value := by
  have haverage : 0 ≤ expected M cert.minMix τ := by
    rw [expected_rows]
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (cert.minMix.nonneg a) (hrows a)
  exact haverage.trans (cert.upper M τ)

theorem ValueCertificate.zero_min_weight_of_positive_row
    (M : A → B → ℝ) (cert : ValueCertificate M)
    (hzero : cert.value = 0) (a : A)
    (hpositive : ∀ b, 0 < M a b) :
    cert.minMix.prob a = 0 := by
  classical
  letI : Nonempty B := cert.maxMix.nonempty
  obtain ⟨b₀, hmin⟩ := Finite.exists_min (M a)
  let rowValue : A → ℝ := fun a' =>
    ∑ b, cert.maxMix.prob b * M a' b
  have hrowpos : 0 < rowValue a := by
    have hweighted : M a b₀ ≤ rowValue a := by
      calc
        M a b₀ = ∑ b, cert.maxMix.prob b * M a b₀ := by
          rw [← Finset.sum_mul, cert.maxMix.sum_one, one_mul]
        _ ≤ rowValue a := by
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (hmin b)
            (cert.maxMix.nonneg b)
    exact (hpositive b₀).trans_le hweighted
  have hall : ∀ a', 0 ≤ rowValue a' := by
    intro a'
    have hb := cert.max_bound a'
    rw [hzero] at hb
    exact hb
  have hsum : (∑ a', cert.minMix.prob a' * rowValue a') ≤ 0 := by
    have hb := cert.upper M cert.maxMix
    rw [expected_rows, hzero] at hb
    exact hb
  have hrest : 0 ≤ ∑ a' ∈ Finset.univ.erase a,
      cert.minMix.prob a' * rowValue a' := by
    apply Finset.sum_nonneg
    intro a' _
    exact mul_nonneg (cert.minMix.nonneg a') (hall a')
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun a' => cert.minMix.prob a' * rowValue a')
    (Finset.mem_univ a)
  have hprod : cert.minMix.prob a * rowValue a ≤ 0 := by
    linarith
  by_contra hne
  have hprob : 0 < cert.minMix.prob a :=
    lt_of_le_of_ne (cert.minMix.nonneg a) (Ne.symm hne)
  have hprodpos := mul_pos hprob hrowpos
  linarith

noncomputable def ValueCertificate.restrict_rows
    (M : A → B → ℝ) (cert : ValueCertificate M)
    (P : A → Prop) [DecidablePred P]
    (hzero : ∀ a, ¬P a → cert.minMix.prob a = 0) :
    ValueCertificate (fun a : {a : A // P a} => M a.val) where
  value := cert.value
  minMix := cert.minMix.restrict P hzero
  maxMix := cert.maxMix
  min_bound := by
    classical
    intro b
    have hsum :
        (∑ a : {a : A // P a}, cert.minMix.prob a.val * M a.val b) =
          ∑ a, cert.minMix.prob a * M a b := by
      calc
        _ = ∑ a ∈ Finset.univ.filter P,
            cert.minMix.prob a * M a b := by
              symm
              apply Finset.sum_subtype
              intro a
              simp
        _ = ∑ a, cert.minMix.prob a * M a b := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro a _
              by_cases hp : P a
              · simp [hp]
              · simp [hp, hzero a hp]
    change (∑ a : {a : A // P a},
      cert.minMix.prob a.val * M a.val b) ≤ cert.value
    rw [hsum]
    exact cert.min_bound b
  max_bound := fun a => cert.max_bound a.val

end MixedLabelSetting

import StochasticLabelSetting.FiniteGame
/-!
Finite real matrix-game minimax dependency. Compactness gives an optimal
Min strategy. Convex separation from the strict lower orthant supplies
nonnegative Max weights; their normalization yields a full value certificate.
-/

namespace MixedLabelSetting

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

noncomputable def rowWorst (M : A → B → ℝ) (p : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun b => ∑ a, p a * M a b)

theorem rowWorst_continuous (M : A → B → ℝ) :
    Continuous (rowWorst M) := by
  unfold rowWorst
  apply Continuous.finset_sup'_apply Finset.univ_nonempty
  intro b _
  fun_prop

theorem column_le_rowWorst (M : A → B → ℝ)
    (p : A → ℝ) (b : B) :
    (∑ a, p a * M a b) ≤ rowWorst M p := by
  unfold rowWorst
  exact Finset.le_sup' (fun b => ∑ a, p a * M a b)
    (Finset.mem_univ b)

theorem min_strategy_attains (M : A → B → ℝ) :
    ∃ σ : Mix A, ∀ ρ : Mix A,
      rowWorst M σ.prob ≤ rowWorst M ρ.prob := by
  classical
  have hcompact : IsCompact (stdSimplex ℝ A) :=
    isCompact_stdSimplex ℝ A
  let a₀ : A := Classical.choice ‹Nonempty A›
  have hnonempty : (stdSimplex ℝ A).Nonempty :=
    ⟨(fun a : A => if a₀ = a then (1 : ℝ) else 0),
      ite_eq_mem_stdSimplex ℝ a₀⟩
  obtain ⟨p, hp, hmin⟩ :=
    hcompact.exists_isMinOn hnonempty
      (rowWorst_continuous M).continuousOn
  let σ : Mix A := ⟨p, hp.1, hp.2⟩
  refine ⟨σ, ?_⟩
  intro ρ
  exact hmin ⟨ρ.nonneg, ρ.sum_one⟩

noncomputable def colGuarantee (M : A → B → ℝ) (q : B → ℝ) : ℝ :=
  -rowWorst (fun b a => -M a b) q

noncomputable def rowLinear (M : A → B → ℝ) :
    (A → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun := fun p b => ∑ a, p a * M a b
  map_add' := by
    intro p q
    funext b
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c p
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc,
      Finset.mul_sum, RingHom.id_apply]

noncomputable def rowPayoffSet (M : A → B → ℝ) : Set (B → ℝ) :=
  rowLinear M '' stdSimplex ℝ A

theorem rowPayoffSet_compact (M : A → B → ℝ) :
    IsCompact (rowPayoffSet M) := by
  unfold rowPayoffSet
  exact (isCompact_stdSimplex ℝ A).image
    (rowLinear M).continuous_of_finiteDimensional

theorem rowPayoffSet_convex (M : A → B → ℝ) :
    Convex ℝ (rowPayoffSet M) := by
  unfold rowPayoffSet
  exact (convex_stdSimplex ℝ A).linear_image (rowLinear M)

theorem pureRow_mem_rowPayoffSet (M : A → B → ℝ) (a : A) :
    M a ∈ rowPayoffSet M := by
  classical
  let p : A → ℝ := fun i => if a = i then 1 else 0
  have hp : p ∈ stdSimplex ℝ A := ite_eq_mem_stdSimplex ℝ a
  refine ⟨p, hp, ?_⟩
  funext b
  simp [rowLinear, p]

def lowerOrthant (v : ℝ) : Set (B → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Iio v)

theorem lowerOrthant_open (v : ℝ) :
    IsOpen (lowerOrthant (B := B) v) := by
  unfold lowerOrthant
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Iio)

theorem lowerOrthant_convex (v : ℝ) :
    Convex ℝ (lowerOrthant (B := B) v) := by
  unfold lowerOrthant
  exact convex_pi (fun _ _ => convex_Iio v)

theorem lowerOrthant_disjoint_rowPayoffSet (M : A → B → ℝ)
    (σ : Mix A) (hmin : ∀ ρ : Mix A,
      rowWorst M σ.prob ≤ rowWorst M ρ.prob) :
    Disjoint (lowerOrthant (B := B) (rowWorst M σ.prob))
      (rowPayoffSet M) := by
  apply Set.disjoint_left.mpr
  intro z hz hzM
  obtain ⟨p, hp, rfl⟩ := hzM
  let ρ : Mix A := ⟨p, hp.1, hp.2⟩
  have hlt : rowWorst M p < rowWorst M σ.prob := by
    unfold rowWorst
    apply (Finset.sup'_lt_iff _).2
    intro b _
    exact hz b (Set.mem_univ b)
  exact (not_lt_of_ge (hmin ρ)) hlt

theorem rowPayoffSet_separation (M : A → B → ℝ)
    (σ : Mix A) (hmin : ∀ ρ : Mix A,
      rowWorst M σ.prob ≤ rowWorst M ρ.prob) :
    ∃ (f : StrongDual ℝ (B → ℝ)) (u : ℝ),
      (∀ z ∈ lowerOrthant (B := B) (rowWorst M σ.prob), f z < u) ∧
      ∀ z ∈ rowPayoffSet M, u ≤ f z := by
  exact geometric_hahn_banach_open
    (lowerOrthant_convex (B := B) _)
    (lowerOrthant_open (B := B) _)
    (rowPayoffSet_convex M)
    (lowerOrthant_disjoint_rowPayoffSet M σ hmin)

private theorem separator_nonneg_on_ray
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (x e : E) (f : E →ₗ[ℝ] ℝ) (u : ℝ)
    (hray : ∀ n : ℕ, x - (n : ℝ) • e ∈ s)
    (hupper : ∀ z ∈ s, f z < u) :
    0 ≤ f e := by
  by_contra h
  have hneg : f e < 0 := lt_of_not_ge h
  obtain ⟨n, hn⟩ := exists_nat_gt ((u - f x) / (-f e))
  have hbound := hupper (x - (n : ℝ) • e) (hray n)
  have hdenom : 0 < -f e := by linarith
  have hmul : u - f x < (n : ℝ) * (-f e) := by
    exact (div_lt_iff₀ hdenom).mp hn
  simp only [map_sub, map_smul, smul_eq_mul, RingHom.id_apply] at hbound
  linarith

theorem separator_nonneg_coordinate [DecidableEq B] (v : ℝ)
    (f : StrongDual ℝ (B → ℝ)) (u : ℝ)
    (hupper : ∀ z ∈ lowerOrthant (B := B) v, f z < u)
    (b : B) : 0 ≤ f (Pi.single b 1) := by
  classical
  let x : B → ℝ := fun _ => v - 1
  have hray (n : ℕ) :
      x - (n : ℝ) • Pi.single b (1 : ℝ) ∈
        lowerOrthant (B := B) v := by
    intro c _
    by_cases h : b = c
    · subst c
      change (x - (n : ℝ) • (Pi.single b (1 : ℝ) : B → ℝ)) b < v
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      change v - 1 - (n : ℝ) < v
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    · change (x - (n : ℝ) • (Pi.single b (1 : ℝ) : B → ℝ)) c < v
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply,
        if_neg (Ne.symm h), smul_zero, sub_zero]
      change v - 1 < v
      linarith
  exact separator_nonneg_on_ray
    (lowerOrthant (B := B) v) x (Pi.single b 1)
    f.toLinearMap u hray hupper

theorem separatingFunctional_expansion [DecidableEq B]
    (f : StrongDual ℝ (B → ℝ)) (z : B → ℝ) :
    f z = ∑ b, z b * f (Pi.single b 1) := by
  classical
  have hsingle (b : B) :
      Pi.single b (z b) = (z b) • (Pi.single b (1 : ℝ) : B → ℝ) := by
    ext c
    by_cases h : c = b <;> simp [Pi.single_apply, h]
  have hsum : (∑ b, Pi.single b (z b)) = z := by
    ext c
    simp [Finset.sum_apply, Finset.sum_pi_single]
  calc
    f z = f (∑ b, Pi.single b (z b)) := by rw [hsum]
    _ = ∑ b, f (Pi.single b (z b)) := map_sum f _ _
    _ = ∑ b, z b * f (Pi.single b 1) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [hsingle b, map_smul]
      simp [smul_eq_mul]

theorem separatingFunctional_weight_sum_pos [DecidableEq B]
    (M : A → B → ℝ) (σ : Mix A)
    (f : StrongDual ℝ (B → ℝ)) (u : ℝ)
    (hupper : ∀ z ∈ lowerOrthant (B := B) (rowWorst M σ.prob), f z < u)
    (hlower : ∀ z ∈ rowPayoffSet M, u ≤ f z) :
    0 < ∑ b, f (Pi.single b 1) := by
  classical
  have hn (b : B) : 0 ≤ f (Pi.single b 1) :=
    separator_nonneg_coordinate (B := B)
      (rowWorst M σ.prob) f u hupper b
  have hsum_nonneg : 0 ≤ ∑ b, f (Pi.single b 1) :=
    Finset.sum_nonneg (fun b _ => hn b)
  by_contra h
  have hsum_zero : (∑ b, f (Pi.single b 1)) = 0 := by
    exact le_antisymm (le_of_not_gt h) hsum_nonneg
  have hweight_zero (b : B) : f (Pi.single b 1) = 0 := by
    have hb := Finset.single_le_sum
      (fun c _ => hn c) (Finset.mem_univ b)
    have hnon := hn b
    linarith
  have hfzero (z : B → ℝ) : f z = 0 := by
    rw [separatingFunctional_expansion f z]
    simp [hweight_zero]
  let x : B → ℝ := fun _ => rowWorst M σ.prob - 1
  have hx : x ∈ lowerOrthant (B := B) (rowWorst M σ.prob) := by
    intro b _
    change rowWorst M σ.prob - 1 < rowWorst M σ.prob
    linarith
  have hy : rowLinear M σ.prob ∈ rowPayoffSet M := by
    exact ⟨σ.prob, ⟨σ.nonneg, σ.sum_one⟩, rfl⟩
  have hlt := hupper x hx
  have hge := hlower (rowLinear M σ.prob) hy
  rw [hfzero] at hlt hge
  linarith

theorem separator_threshold_le [DecidableEq B]
    (v : ℝ) (f : StrongDual ℝ (B → ℝ)) (u : ℝ)
    (hupper : ∀ z ∈ lowerOrthant (B := B) v, f z < u)
    (hW : 0 < ∑ b, f (Pi.single b 1)) :
    v * (∑ b, f (Pi.single b 1)) ≤ u := by
  classical
  let W := ∑ b, f (Pi.single b 1)
  by_contra h
  have hgt : u < v * W := lt_of_not_ge h
  have hdiv : u / W < v := (div_lt_iff₀ hW).2 hgt
  obtain ⟨t, htlo, hthi⟩ := exists_between hdiv
  have htmem : (fun _ : B => t) ∈ lowerOrthant (B := B) v := by
    intro b _
    exact hthi
  have hlt := hupper (fun _ : B => t) htmem
  rw [separatingFunctional_expansion] at hlt
  simp only [← Finset.mul_sum] at hlt
  have hmul : u < t * W := (div_lt_iff₀ hW).1 htlo
  dsimp [W] at hmul
  linarith

noncomputable def separatorMix [DecidableEq B]
    (f : StrongDual ℝ (B → ℝ))
    (hn : ∀ b, 0 ≤ f (Pi.single b 1))
    (hW : 0 < ∑ b, f (Pi.single b 1)) : Mix B where
  prob := fun b => f (Pi.single b 1) / ∑ c, f (Pi.single c 1)
  nonneg := fun b => div_nonneg (hn b) hW.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hW)

theorem separatorMix_row_lower [DecidableEq B]
    (M : A → B → ℝ) (σ : Mix A)
    (f : StrongDual ℝ (B → ℝ)) (u : ℝ)
    (hupper : ∀ z ∈ lowerOrthant (B := B) (rowWorst M σ.prob), f z < u)
    (hlower : ∀ z ∈ rowPayoffSet M, u ≤ f z)
    (hn : ∀ b, 0 ≤ f (Pi.single b 1))
    (hW : 0 < ∑ b, f (Pi.single b 1))
    (a : A) :
    rowWorst M σ.prob ≤
      ∑ b, (separatorMix f hn hW).prob b * M a b := by
  have hthreshold := separator_threshold_le
    (rowWorst M σ.prob) f u hupper hW
  have hrow := hlower (M a) (pureRow_mem_rowPayoffSet M a)
  rw [separatingFunctional_expansion] at hrow
  have hnum : rowWorst M σ.prob * (∑ b, f (Pi.single b 1)) ≤
      ∑ b, M a b * f (Pi.single b 1) :=
    hthreshold.trans hrow
  have hdiv := (le_div_iff₀ hW).2 hnum
  calc
    rowWorst M σ.prob ≤
        (∑ b, M a b * f (Pi.single b 1)) /
          (∑ b, f (Pi.single b 1)) := hdiv
    _ = ∑ b, (separatorMix f hn hW).prob b * M a b := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro b _
      dsimp [separatorMix]
      ring

theorem finiteGameCertificate_nonempty (M : A → B → ℝ) :
    Nonempty (ValueCertificate M) := by
  classical
  obtain ⟨σ, hmin⟩ := min_strategy_attains M
  obtain ⟨f, u, hupper, hlower⟩ :=
    rowPayoffSet_separation M σ hmin
  let hn : ∀ b, 0 ≤ f (Pi.single b 1) :=
    fun b => separator_nonneg_coordinate
      (rowWorst M σ.prob) f u hupper b
  have hW : 0 < ∑ b, f (Pi.single b 1) :=
    separatingFunctional_weight_sum_pos M σ f u hupper hlower
  exact ⟨{
    value := rowWorst M σ.prob
    minMix := σ
    maxMix := separatorMix f hn hW
    min_bound := fun b => column_le_rowWorst M σ.prob b
    max_bound := fun a =>
      separatorMix_row_lower M σ f u hupper hlower hn hW a
  }⟩

noncomputable def finiteGameCertificate (M : A → B → ℝ) :
    ValueCertificate M :=
  Classical.choice (finiteGameCertificate_nonempty M)

theorem max_strategy_attains (M : A → B → ℝ) :
    ∃ τ : Mix B, ∀ η : Mix B,
      colGuarantee M η.prob ≤ colGuarantee M τ.prob := by
  obtain ⟨τ, hτ⟩ := min_strategy_attains
    (A := B) (B := A) (fun b a => -M a b)
  refine ⟨τ, ?_⟩
  intro η
  have h := hτ η
  dsimp [colGuarantee]
  linarith

theorem expected_le_rowWorst (M : A → B → ℝ)
    (σ : Mix A) (τ : Mix B) :
    expected M σ τ ≤ rowWorst M σ.prob := by
  unfold expected
  calc
    (∑ b, τ.prob b * ∑ a, σ.prob a * M a b) ≤
        ∑ b, τ.prob b * rowWorst M σ.prob := by
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left
            (column_le_rowWorst M σ.prob b) (τ.nonneg b)
    _ = rowWorst M σ.prob := by
      rw [← Finset.sum_mul, τ.sum_one, one_mul]

theorem colGuarantee_le_expected (M : A → B → ℝ)
    (σ : Mix A) (τ : Mix B) :
    colGuarantee M τ.prob ≤ expected M σ τ := by
  have hrow (a : A) :
      colGuarantee M τ.prob ≤ ∑ b, τ.prob b * M a b := by
    have h := column_le_rowWorst
      (fun b a => -M a b) τ.prob a
    simp only [mul_neg, Finset.sum_neg_distrib] at h
    dsimp [colGuarantee]
    linarith
  rw [expected_rows]
  calc
    colGuarantee M τ.prob =
        ∑ a, σ.prob a * colGuarantee M τ.prob := by
          rw [← Finset.sum_mul, σ.sum_one, one_mul]
    _ ≤ ∑ a, σ.prob a * ∑ b, τ.prob b * M a b := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hrow a) (σ.nonneg a)

theorem weak_minimax (M : A → B → ℝ)
    (σ : Mix A) (τ : Mix B) :
    colGuarantee M τ.prob ≤ rowWorst M σ.prob :=
  (colGuarantee_le_expected M σ τ).trans
    (expected_le_rowWorst M σ τ)

end MixedLabelSetting

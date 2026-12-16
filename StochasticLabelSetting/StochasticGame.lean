import StochasticLabelSetting.Labels
/-!
Finite simultaneous stochastic shortest-path games. `none` is the absorbing
terminal; `some x` is a nonterminal state. Min and Max have finite nonempty
action sets that may depend on the state. The joint action determines both
cost and the full successor distribution, including a possible self-loop.
-/

namespace MixedLabelSetting

structure StochasticGame (X : Type*) [Fintype X] where
  MinAction : X → Type
  MaxAction : X → Type
  minFinite : ∀ x, Fintype (MinAction x)
  maxFinite : ∀ x, Fintype (MaxAction x)
  minNonempty : ∀ x, Nonempty (MinAction x)
  maxNonempty : ∀ x, Nonempty (MaxAction x)
  cost : (x : X) → MinAction x → MaxAction x → ℝ
  transition : (x : X) → MinAction x → MaxAction x → Option X → ℝ
  cost_pos : ∀ x a b, 0 < cost x a b
  transition_nonneg : ∀ x a b y, 0 ≤ transition x a b y
  transition_total : ∀ x a b, ∑ y, transition x a b y = 1
  self_lt_one : ∀ x a b, transition x a b (some x) < 1

instance {X : Type*} [Fintype X] (g : StochasticGame X) (x : X) :
    Fintype (g.MinAction x) :=
  g.minFinite x

instance {X : Type*} [Fintype X] (g : StochasticGame X) (x : X) :
    Fintype (g.MaxAction x) :=
  g.maxFinite x

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def StochasticGame.nonselfSupport (g : StochasticGame X)
    (x : X) (a : g.MinAction x) : Finset (Option X) := by
  classical
  exact Finset.univ.filter fun y =>
    y ≠ some x ∧ ∃ b : g.MaxAction x, 0 < g.transition x a b y

theorem StochasticGame.mem_nonselfSupport (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (y : Option X) :
    y ∈ g.nonselfSupport x a ↔
      y ≠ some x ∧ ∃ b : g.MaxAction x, 0 < g.transition x a b y := by
  classical
  simp [StochasticGame.nonselfSupport]

theorem StochasticGame.newly_usable_contains (g : StochasticGame X)
    (x : X) (a : g.MinAction x)
    (settled : Finset (Option X)) (z : Option X)
    (hnew : g.nonselfSupport x a ⊆ insert z settled)
    (hold : ¬g.nonselfSupport x a ⊆ settled) :
    z ∈ g.nonselfSupport x a := by
  by_contra hz
  apply hold
  intro y hy
  rcases Finset.mem_insert.mp (hnew hy) with rfl | hys
  · exact False.elim (hz hy)
  · exact hys

theorem StochasticGame.transition_one_other_zero (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (y w : Option X) (hy : g.transition x a b y = 1)
    (hwy : w ≠ y) : g.transition x a b w = 0 := by
  classical
  let f : Option X → ℝ := g.transition x a b
  have hsplit :
      (∑ z ∈ Finset.univ.erase y, f z) + f y = ∑ z, f z :=
    Finset.sum_erase_add Finset.univ f (Finset.mem_univ y)
  have hzero : (∑ z ∈ Finset.univ.erase y, f z) = 0 := by
    dsimp [f] at hsplit
    rw [g.transition_total x a b, hy] at hsplit
    linarith
  have hnonneg : ∀ z ∈ Finset.univ.erase y, 0 ≤ f z := by
    intro z _
    exact g.transition_nonneg x a b z
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero w
    (Finset.mem_erase.mpr ⟨hwy, Finset.mem_univ w⟩)

theorem StochasticGame.fallback_support_subset (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hjump : ∀ b, g.transition x a b y = 1) :
    g.nonselfSupport x a ⊆ {y} := by
  intro w hw
  obtain ⟨_, b, hpos⟩ := (g.mem_nonselfSupport x a w).mp hw
  by_cases hwy : w = y
  · simpa [hwy]
  · have hzero := g.transition_one_other_zero x a b y w (hjump b) hwy
    linarith

noncomputable def StochasticGame.nonselfMass (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (y : Option X) : ℝ :=
  if y = some x then 0 else g.transition x a b y

noncomputable def StochasticGame.shiftedPayoff (g : StochasticGame X)
    (x : X) (U : Option X → ℝ) (u : ℝ)
    (a : g.MinAction x) (b : g.MaxAction x) : ℝ :=
  g.cost x a b + (∑ y, g.nonselfMass x a b y * U y) -
    (1 - g.transition x a b (some x)) * u

theorem StochasticGame.fallback_expected_eq (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (y : Option X) (hy : y ≠ some x)
    (hjump : g.transition x a b y = 1)
    (U : Option X → ℝ) :
    (∑ z, g.nonselfMass x a b z * U z) = U y := by
  classical
  have hother (z : Option X) (hzy : z ≠ y) :
      g.nonselfMass x a b z = 0 := by
    have hzero := g.transition_one_other_zero x a b y z hjump hzy
    simp [StochasticGame.nonselfMass, hzero]
  calc
    (∑ z, g.nonselfMass x a b z * U z) =
        g.nonselfMass x a b y * U y := by
          apply Finset.sum_eq_single_of_mem y (Finset.mem_univ y)
          intro z _ hzy
          rw [hother z hzy]
          simp
    _ = U y := by
      simp [StochasticGame.nonselfMass, hy, hjump]

theorem StochasticGame.fallback_shift_le_zero (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hy : y ≠ some x)
    (hjump : ∀ b, g.transition x a b y = 1)
    (d : ℝ) (hcost : ∀ b, g.cost x a b ≤ d)
    (U : Option X → ℝ) :
    ∀ b, g.shiftedPayoff x U (U y + d) a b ≤ 0 := by
  intro b
  have hmean := g.fallback_expected_eq x a b y hy (hjump b) U
  have hself : g.transition x a b (some x) = 0 :=
    g.transition_one_other_zero x a b y (some x)
      (hjump b) hy.symm
  dsimp [StochasticGame.shiftedPayoff]
  rw [hmean, hself]
  linarith [hcost b]

theorem StochasticGame.fallback_test_value_nonpositive (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hy : y ≠ some x)
    (hjump : ∀ b, g.transition x a b y = 1)
    (d : ℝ) (hcost : ∀ b, g.cost x a b ≤ d)
    (U : Option X → ℝ)
    (cert : ValueCertificate (g.shiftedPayoff x U (U y + d))) :
    cert.value ≤ 0 := by
  have hrow := cert.max_bound a
  have hsum :
      (∑ b, cert.maxMix.prob b *
        g.shiftedPayoff x U (U y + d) a b) ≤ 0 := by
    calc
      (∑ b, cert.maxMix.prob b *
        g.shiftedPayoff x U (U y + d) a b) ≤
          ∑ b, cert.maxMix.prob b * 0 := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_left
              (g.fallback_shift_le_zero x a y hy hjump d hcost U b)
              (cert.maxMix.nonneg b)
      _ = 0 := by simp
  exact le_trans hrow hsum

theorem crossing_edge_of_reachable {α : Type*} [DecidableEq α]
    (R : α → α → Prop) (settled : Finset α)
    (start finish : α)
    (hpath : Relation.ReflTransGen R start finish)
    (hstart : start ∉ settled) (hfinish : finish ∈ settled) :
    ∃ u v, R u v ∧ u ∉ settled ∧ v ∈ settled := by
  by_contra hcross
  have hback (u v : α) (huv : R u v) (hv : v ∈ settled) :
      u ∈ settled := by
    by_contra hu
    exact hcross ⟨u, v, huv, hu, hv⟩
  have hmem : start ∈ settled := by
    exact Relation.ReflTransGen.head_induction_on
      (motive := fun a _ => a ∈ settled) hpath hfinish
      (fun huv _ ih => hback _ _ huv ih)
  exact hstart hmem

theorem StochasticGame.exists_usable_fallback (g : StochasticGame X)
    (R : Option X → Option X → Prop)
    (hreach : ∀ x, Relation.ReflTransGen R (some x) none)
    (hfallback : ∀ x y, R (some x) y →
      ∃ a : g.MinAction x, ∀ b, g.transition x a b y = 1)
    (settled : Finset (Option X))
    (hterminal : none ∈ settled)
    (hunsettled : ∃ x, some x ∉ settled) :
    ∃ x, ∃ a : g.MinAction x,
      some x ∉ settled ∧ g.nonselfSupport x a ⊆ settled := by
  obtain ⟨x₀, hx₀⟩ := hunsettled
  obtain ⟨u, v, huv, hu, hv⟩ :=
    crossing_edge_of_reachable R settled (some x₀) none
      (hreach x₀) hx₀ hterminal
  cases u with
  | none => exact False.elim (hu hterminal)
  | some x =>
      obtain ⟨a, ha⟩ := hfallback x v huv
      refine ⟨x, a, hu, ?_⟩
      exact (g.fallback_support_subset x a v ha).trans
        (Finset.singleton_subset_iff.mpr hv)

noncomputable def StochasticGame.localBase (g : StochasticGame X)
    (x : X) (U : Option X → ℝ)
    (a : g.MinAction x) (b : g.MaxAction x) : ℝ :=
  g.cost x a b + ∑ y, g.nonselfMass x a b y * U y

noncomputable def StochasticGame.localSlope (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x) : ℝ :=
  1 - g.transition x a b (some x)

theorem StochasticGame.shiftedPayoff_eq_shifted (g : StochasticGame X)
    (x : X) (U : Option X → ℝ) (u : ℝ) :
    g.shiftedPayoff x U u = shifted (g.localBase x U) (g.localSlope x) u :=
  rfl

theorem StochasticGame.localSlope_bounds (g : StochasticGame X)
    (x : X) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ a b, ε ≤ g.localSlope x a b) ∧
      (∀ a b, g.localSlope x a b ≤ 1) := by
  letI : Nonempty (g.MinAction x) := g.minNonempty x
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  obtain ⟨ε, hε, hlo⟩ := finite_uniform_positive
    (g.localSlope x) (by
      intro a b
      dsimp [StochasticGame.localSlope]
      linarith [g.self_lt_one x a b])
  refine ⟨ε, hε, hlo, ?_⟩
  intro a b
  dsimp [StochasticGame.localSlope]
  linarith [g.transition_nonneg x a b (some x)]

theorem StochasticGame.local_root_exists_of_certificates
    (g : StochasticGame X) (x : X) (U : Option X → ℝ)
    (hall : ∀ u : ℝ,
      Nonempty (ValueCertificate (g.shiftedPayoff x U u))) :
    ∃ root : ℝ,
      ∃ cert : ValueCertificate (g.shiftedPayoff x U root),
        cert.value = 0 := by
  obtain ⟨ε, hε, hlo, hhi⟩ := g.localSlope_bounds x
  have hall' : ∀ u : ℝ,
      Nonempty (ValueCertificate
        (shifted (g.localBase x U) (g.localSlope x) u)) := by
    intro u
    rw [← g.shiftedPayoff_eq_shifted x U u]
    exact hall u
  obtain ⟨root, cert, hzero⟩ :=
    shifted_root_exists_of_certificates
      (g.localBase x U) (g.localSlope x) ε 1 hε (by norm_num)
      hlo hhi hall'
  exact ⟨root, cert, hzero⟩

theorem StochasticGame.local_root_exists
    (g : StochasticGame X) (x : X) (U : Option X → ℝ) :
    ∃ root : ℝ,
      ∃ cert : ValueCertificate (g.shiftedPayoff x U root),
        cert.value = 0 := by
  letI : Nonempty (g.MinAction x) := g.minNonempty x
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  apply g.local_root_exists_of_certificates x U
  intro u
  exact finiteGameCertificate_nonempty (g.shiftedPayoff x U u)

theorem StochasticGame.fallback_root_upper_bound
    (g : StochasticGame X) (x : X)
    (a : g.MinAction x) (y : Option X) (hy : y ≠ some x)
    (hjump : ∀ b, g.transition x a b y = 1)
    (d : ℝ) (hcost : ∀ b, g.cost x a b ≤ d)
    (U : Option X → ℝ) (root : ℝ)
    (croot : ValueCertificate (g.shiftedPayoff x U root))
    (hroot : croot.value = 0) :
    root ≤ U y + d := by
  letI : Nonempty (g.MinAction x) := g.minNonempty x
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let ctest : ValueCertificate
      (g.shiftedPayoff x U (U y + d)) :=
    finiteGameCertificate (g.shiftedPayoff x U (U y + d))
  have htest := g.fallback_test_value_nonpositive
    x a y hy hjump d hcost U ctest
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  exact root_le_of_nonpositive_value
    (g.localBase x U) (g.localSlope x) ε hε hlo
    (U y + d) root ctest croot htest hroot

theorem StochasticGame.local_root_nonnegative
    (g : StochasticGame X) (x : X)
    (U : Option X → ℝ) (hU : ∀ y, 0 ≤ U y)
    (root : ℝ)
    (croot : ValueCertificate (g.shiftedPayoff x U root))
    (hroot : croot.value = 0) :
    0 ≤ root := by
  letI : Nonempty (g.MinAction x) := g.minNonempty x
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let c0 : ValueCertificate (g.shiftedPayoff x U 0) :=
    finiteGameCertificate (g.shiftedPayoff x U 0)
  have h0 : 0 ≤ c0.value := by
    apply c0.nonneg_of_entries
    intro a b
    have hsum : 0 ≤ ∑ y, g.nonselfMass x a b y * U y := by
      apply Finset.sum_nonneg
      intro y _
      have hp : 0 ≤ g.nonselfMass x a b y := by
        unfold StochasticGame.nonselfMass
        split_ifs
        · exact le_refl 0
        · exact g.transition_nonneg x a b y
      exact mul_nonneg hp (hU y)
    dsimp [StochasticGame.shiftedPayoff]
    nlinarith [g.cost_pos x a b]
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  exact root_ge_of_nonnegative_value
    (g.localBase x U) (g.localSlope x) ε hε hlo
    0 root c0 croot h0 hroot

theorem StochasticGame.restricted_fallback_root_upper
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (a : g.MinAction x)
    (heligible : g.nonselfSupport x a ⊆ settled)
    (y : Option X) (hy : y ≠ some x)
    (hjump : ∀ b, g.transition x a b y = 1)
    (d : ℝ) (hcost : ∀ b, g.cost x a b ≤ d)
    (U : Option X → ℝ) (root : ℝ)
    (ctest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U (U y + d) row.val))
    (croot : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root row.val))
    (hroot : croot.value = 0) :
    root ≤ U y + d := by
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  let row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} := ⟨a, heligible⟩
  let base : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun r b => g.localBase x U r.val b
  let slope : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun r b => g.localSlope x r.val b
  have hslope : ∀ r b, ε ≤ slope r b :=
    fun r b => hlo r.val b
  have hrow : ∀ b, shifted base slope (U y + d) row b ≤ 0 := by
    intro b
    exact g.fallback_shift_le_zero x a y hy hjump d hcost U b
  exact root_le_of_row_test base slope ε hε hslope
    row (U y + d) root hrow ctest croot hroot

theorem StochasticGame.restricted_root_exists_of_certificates
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (U : Option X → ℝ)
    (hall : ∀ u : ℝ, Nonempty (ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U u row.val))) :
    ∃ root : ℝ,
      ∃ cert : ValueCertificate
        (fun row : {a : g.MinAction x //
          g.nonselfSupport x a ⊆ settled} =>
          g.shiftedPayoff x U root row.val),
        cert.value = 0 := by
  obtain ⟨ε, hε, hlo, hhi⟩ := g.localSlope_bounds x
  let base : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun r b => g.localBase x U r.val b
  let slope : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun r b => g.localSlope x r.val b
  have hall' : ∀ u : ℝ,
      Nonempty (ValueCertificate (shifted base slope u)) := hall
  obtain ⟨root, cert, hzero⟩ :=
    shifted_root_exists_of_certificates base slope ε 1 hε
      (by norm_num) (fun r b => hlo r.val b)
      (fun r b => hhi r.val b) hall'
  exact ⟨root, cert, hzero⟩

theorem StochasticGame.restricted_root_exists
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (a : g.MinAction x) (ha : g.nonselfSupport x a ⊆ settled)
    (U : Option X → ℝ) :
    ∃ root : ℝ,
      ∃ cert : ValueCertificate
        (fun row : {a : g.MinAction x //
          g.nonselfSupport x a ⊆ settled} =>
          g.shiftedPayoff x U root row.val),
        cert.value = 0 := by
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} := ⟨⟨a, ha⟩⟩
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  apply g.restricted_root_exists_of_certificates x settled U
  intro u
  exact finiteGameCertificate_nonempty
    (fun row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} =>
      g.shiftedPayoff x U u row.val)

theorem StochasticGame.restricted_root_unique
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (U : Option X → ℝ) (u v : ℝ)
    (cu : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U u row.val))
    (cv : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U v row.val))
    (hu : cu.value = 0) (hv : cv.value = 0) : u = v := by
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  exact shifted_root_unique
    (fun row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} => g.localBase x U row.val)
    (fun row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} => g.localSlope x row.val)
    ε hε (fun row b => hlo row.val b) u v cu cv hu hv

theorem StochasticGame.nonselfMass_nonneg (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (y : Option X) : 0 ≤ g.nonselfMass x a b y := by
  unfold StochasticGame.nonselfMass
  split_ifs
  · exact le_refl 0
  · exact g.transition_nonneg x a b y

theorem StochasticGame.restricted_root_nonnegative
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (U : Option X → ℝ) (hU : ∀ y, 0 ≤ U y)
    (root : ℝ)
    (croot : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root row.val))
    (hroot : croot.value = 0) :
    0 ≤ root := by
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} :=
    croot.minMix.nonempty
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let base : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun row b => g.localBase x U row.val b
  let slope : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun row b => g.localSlope x row.val b
  let c0 : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U 0 row.val) :=
    finiteGameCertificate _
  have h0 : 0 ≤ c0.value := by
    apply c0.nonneg_of_entries
    intro row b
    have hsum : 0 ≤ ∑ y, g.nonselfMass x row.val b y * U y := by
      apply Finset.sum_nonneg
      intro y _
      exact mul_nonneg (g.nonselfMass_nonneg x row.val b y) (hU y)
    dsimp [StochasticGame.shiftedPayoff]
    nlinarith [g.cost_pos x row.val b]
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  exact root_ge_of_nonnegative_value base slope ε hε
    (fun row b => hlo row.val b) 0 root c0 croot h0 hroot

theorem StochasticGame.restricted_test_value_nonnegative_of_le_root
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (U : Option X → ℝ) (test root : ℝ)
    (htest : test ≤ root)
    (ctest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U test row.val))
    (croot : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root row.val))
    (hroot : croot.value = 0) :
    0 ≤ ctest.value := by
  have hpoint (row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled}) (b : g.MaxAction x) :
      g.shiftedPayoff x U root row.val b ≤
        g.shiftedPayoff x U test row.val b := by
    have hslope : 0 ≤ 1 - g.transition x row.val b (some x) := by
      linarith [g.self_lt_one x row.val b]
    have hprod := mul_nonneg hslope (sub_nonneg.mpr htest)
    dsimp [StochasticGame.shiftedPayoff]
    nlinarith
  have hle := ValueCertificate.value_le_of_pointwise
    _ _ croot ctest hpoint
  linarith

theorem StochasticGame.restricted_test_le_root_of_nonnegative_value
    (g : StochasticGame X) (x : X)
    (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (U : Option X → ℝ) (test root : ℝ)
    (ctest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U test row.val))
    (croot : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root row.val))
    (htest : 0 ≤ ctest.value) (hroot : croot.value = 0) :
    test ≤ root := by
  let base : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun row b => g.localBase x U row.val b
  let slope : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} → g.MaxAction x → ℝ :=
    fun row b => g.localSlope x row.val b
  obtain ⟨ε, hε, hlo, _⟩ := g.localSlope_bounds x
  exact root_ge_of_nonnegative_value base slope ε hε
    (fun row b => hlo row.val b) test root
    ctest croot htest hroot

theorem StochasticGame.self_add_nonself_total (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x) :
    g.transition x a b (some x) +
      (∑ y, g.nonselfMass x a b y) = 1 := by
  classical
  let self : Option X := some x
  have hsplit :
      (∑ y ∈ Finset.univ.erase self, g.transition x a b y) +
        g.transition x a b self = ∑ y, g.transition x a b y :=
    Finset.sum_erase_add Finset.univ (g.transition x a b)
      (Finset.mem_univ self)
  have hsum_eq :
      (∑ y ∈ Finset.univ.erase self, g.nonselfMass x a b y) =
        ∑ y ∈ Finset.univ.erase self, g.transition x a b y := by
    apply Finset.sum_congr rfl
    intro y hy
    have hneq : y ≠ self := (Finset.mem_erase.mp hy).1
    simp [StochasticGame.nonselfMass, self, hneq]
  have hmass : (∑ y, g.nonselfMass x a b y) =
      ∑ y ∈ Finset.univ.erase self, g.transition x a b y := by
    calc
      (∑ y, g.nonselfMass x a b y) =
          (∑ y ∈ Finset.univ.erase self, g.nonselfMass x a b y) +
            g.nonselfMass x a b self :=
        (Finset.sum_erase_add Finset.univ (g.nonselfMass x a b)
          (Finset.mem_univ self)).symm
      _ = ∑ y ∈ Finset.univ.erase self, g.transition x a b y := by
        rw [hsum_eq]
        simp [StochasticGame.nonselfMass, self]
  rw [hmass]
  have htotal := g.transition_total x a b
  dsimp [self] at hsplit
  linarith

theorem StochasticGame.nonselfMass_zero_of_not_support (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (y : Option X) (hy : y ∉ g.nonselfSupport x a) :
    g.nonselfMass x a b y = 0 := by
  by_cases hself : y = some x
  · simp [StochasticGame.nonselfMass, hself]
  · have hnotpos : ¬0 < g.transition x a b y := by
      intro hpos
      exact hy ((g.mem_nonselfSupport x a y).mpr
        ⟨hself, ⟨b, hpos⟩⟩)
    have hzero : g.transition x a b y = 0 :=
      le_antisymm (le_of_not_gt hnotpos)
        (g.transition_nonneg x a b y)
    simp [StochasticGame.nonselfMass, hself, hzero]

theorem StochasticGame.shiftedPayoff_eq_of_agree_on_support
    (g : StochasticGame X) (x : X) (a : g.MinAction x)
    (U V : Option X → ℝ) (u : ℝ)
    (hagree : ∀ y ∈ g.nonselfSupport x a, U y = V y)
    (b : g.MaxAction x) :
    g.shiftedPayoff x U u a b = g.shiftedPayoff x V u a b := by
  have hsum : (∑ y, g.nonselfMass x a b y * U y) =
      ∑ y, g.nonselfMass x a b y * V y := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ g.nonselfSupport x a
    · rw [hagree y hy]
    · rw [g.nonselfMass_zero_of_not_support x a b y hy]
      simp
  dsimp [StochasticGame.shiftedPayoff]
  rw [hsum]

theorem StochasticGame.margin_sum_eq (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (z : Option X) (d : Option X → ℝ) :
    (∑ y ∈ Finset.univ.erase z, g.nonselfMass x a b y * d y) =
      ∑ y ∈ (g.nonselfSupport x a).erase z,
        g.transition x a b y * d y := by
  classical
  have hsub : (g.nonselfSupport x a).erase z ⊆ Finset.univ.erase z := by
    intro y hy
    exact Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩
  have hg : ∀ y ∈ Finset.univ.erase z \
      (g.nonselfSupport x a).erase z,
      g.nonselfMass x a b y * d y = 0 := by
    intro y hy
    obtain ⟨hyErase, hyNot⟩ := Finset.mem_sdiff.mp hy
    have hyz : y ≠ z := (Finset.mem_erase.mp hyErase).1
    have hyNotSupport : y ∉ g.nonselfSupport x a := by
      intro hySupport
      exact hyNot (Finset.mem_erase.mpr ⟨hyz, hySupport⟩)
    rw [g.nonselfMass_zero_of_not_support x a b y hyNotSupport]
    simp
  have hfg : ∀ y ∈ (g.nonselfSupport x a).erase z,
      g.transition x a b y * d y =
        g.nonselfMass x a b y * d y := by
    intro y hy
    have hySupport := (Finset.mem_erase.mp hy).2
    have hneSelf := ((g.mem_nonselfSupport x a y).mp hySupport).1
    simp [StochasticGame.nonselfMass, hneSelf]
  exact (Finset.sum_subset_zero_on_sdiff hsub hg hfg).symm

theorem StochasticGame.original_margin_positive_shift (g : StochasticGame X)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (z : Option X) (ℓ : ℝ) (d U : Option X → ℝ)
    (hmargin :
      (∑ y ∈ (g.nonselfSupport x a).erase z,
        g.transition x a b y * d y) < g.cost x a b)
    (hother : ∀ y ∈ g.nonselfSupport x a,
      y ≠ z → ℓ ≤ U y + d y)
    (hz : ℓ ≤ U z) :
    0 < g.cost x a b +
      (∑ y, g.nonselfMass x a b y * U y) -
        (1 - g.transition x a b (some x)) * ℓ := by
  apply positive_new_row z (g.cost x a b) ℓ
    (g.transition x a b (some x)) (g.nonselfMass x a b)
    d U (g.self_add_nonself_total x a b)
    (g.nonselfMass_nonneg x a b)
  · rw [g.margin_sum_eq x a b z d]
    exact hmargin
  · intro y hyz hpos
    have hySupport : y ∈ g.nonselfSupport x a := by
      by_cases hself : y = some x
      · simp [StochasticGame.nonselfMass, hself] at hpos
      · have htrans : 0 < g.transition x a b y := by
          simpa [StochasticGame.nonselfMass, hself] using hpos
        exact (g.mem_nonselfSupport x a y).mpr
          ⟨hself, ⟨b, htrans⟩⟩
    exact hother y hySupport hyz
  · exact hz

structure LabelSettingCriterion (g : StochasticGame X) where
  fallbackCost : X → Option X → ℝ
  fallbackGraph : Option X → Option X → Prop
  reachesTerminal : ∀ x,
    Relation.ReflTransGen fallbackGraph (some x) none
  fallbackAction : ∀ x y, fallbackGraph (some x) y →
    ∃ a : g.MinAction x,
      ∀ b : g.MaxAction x,
        g.transition x a b y = 1 ∧
          g.cost x a b ≤ fallbackCost x y
  everySuccessorHasFallback : ∀ x a y,
    y ∈ g.nonselfSupport x a → fallbackGraph (some x) y
  margin : ∀ x a z,
    z ∈ g.nonselfSupport x a → ∀ b,
      (∑ y ∈ (g.nonselfSupport x a).erase z,
        g.transition x a b y * fallbackCost x y) <
          g.cost x a b

theorem LabelSettingCriterion.exists_uniform_margin
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ η : ℝ, 0 < η ∧
      ∀ x (a : g.MinAction x) z
        (hz : z ∈ g.nonselfSupport x a) (b : g.MaxAction x),
        η ≤ g.cost x a b -
          ∑ y ∈ (g.nonselfSupport x a).erase z,
            g.transition x a b y * C.fallbackCost x y := by
  classical
  let T := Σ x : X, Σ a : g.MinAction x,
    {z : Option X // z ∈ g.nonselfSupport x a} × g.MaxAction x
  letI : Fintype T := inferInstance
  let m : T → ℝ := fun ⟨x, a, z, b⟩ =>
    g.cost x a b -
      ∑ y ∈ (g.nonselfSupport x a).erase z.val,
        g.transition x a b y * C.fallbackCost x y
  have hmpos : ∀ t : T, 0 < m t := by
    intro ⟨x, a, z, b⟩
    dsimp [m]
    exact sub_pos.mpr (C.margin x a z.val z.property b)
  by_cases hT : Nonempty T
  · letI : Nonempty T := hT
    obtain ⟨t, ht⟩ := Finite.exists_min m
    refine ⟨m t, hmpos t, ?_⟩
    intro x a z hz b
    exact ht ⟨x, a, ⟨z, hz⟩, b⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro x a z hz b
    exact False.elim (hT ⟨⟨x, a, ⟨z, hz⟩, b⟩⟩)

theorem LabelSettingCriterion.exists_bucket_threshold
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ η : ℝ, 0 < η ∧
      ∀ x (a : g.MinAction x) z
        (hz : z ∈ g.nonselfSupport x a) (b : g.MaxAction x),
        2 * η ≤ g.cost x a b -
          ∑ y ∈ (g.nonselfSupport x a).erase z,
            g.transition x a b y * C.fallbackCost x y := by
  obtain ⟨m, hmpos, hm⟩ := C.exists_uniform_margin
  refine ⟨m / 2, by linarith, ?_⟩
  intro x a z hz b
  have hb := hm x a z hz b
  linarith

theorem LabelSettingCriterion.bucket_positive_shift
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (η : ℝ) (hη : 0 < η)
    (hmargin : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a) (b : g.MaxAction x),
      2 * η ≤ g.cost x a b -
        ∑ y ∈ (g.nonselfSupport x a).erase z,
          g.transition x a b y * C.fallbackCost x y)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (z : Option X) (hzSupport : z ∈ g.nonselfSupport x a)
    (ℓ : ℝ) (U : Option X → ℝ)
    (hother : ∀ y ∈ g.nonselfSupport x a,
      y ≠ z → ℓ ≤ U y + C.fallbackCost x y)
    (hz : ℓ - η < U z) :
    0 < g.shiftedPayoff x U ℓ a b := by
  have hmargin' :
      (∑ y ∈ Finset.univ.erase z,
        g.nonselfMass x a b y * C.fallbackCost x y) <
          g.cost x a b - η := by
    rw [g.margin_sum_eq x a b z (C.fallbackCost x)]
    linarith [hmargin x a z hzSupport b]
  have hpos := positive_new_row z (g.cost x a b - η) (ℓ - η)
    (g.transition x a b (some x)) (g.nonselfMass x a b)
    (C.fallbackCost x) U
    (g.self_add_nonself_total x a b)
    (g.nonselfMass_nonneg x a b) hmargin'
    (by
      intro y hyz hpos
      have hySupport : y ∈ g.nonselfSupport x a := by
        by_cases hself : y = some x
        · simp [StochasticGame.nonselfMass, hself] at hpos
        · have htrans : 0 < g.transition x a b y := by
            simpa [StochasticGame.nonselfMass, hself] using hpos
          exact (g.mem_nonselfSupport x a y).mpr
            ⟨hself, ⟨b, htrans⟩⟩
      linarith [hother y hySupport hyz])
    (le_of_lt hz)
  have hq : 0 ≤ g.transition x a b (some x) :=
    g.transition_nonneg x a b (some x)
  dsimp [StochasticGame.shiftedPayoff]
  nlinarith [mul_nonneg hq (le_of_lt hη)]

theorem LabelSettingCriterion.support_fallback
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hy : y ∈ g.nonselfSupport x a) :
    ∃ a' : g.MinAction x,
      (∀ b, g.transition x a' b y = 1) ∧
      (∀ b, g.cost x a' b ≤ C.fallbackCost x y) := by
  obtain ⟨a', ha'⟩ := C.fallbackAction x y
    (C.everySuccessorHasFallback x a y hy)
  exact ⟨a', fun b => (ha' b).1, fun b => (ha' b).2⟩

theorem LabelSettingCriterion.support_root_upper_bound
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hy : y ∈ g.nonselfSupport x a)
    (U : Option X → ℝ) (root : ℝ)
    (croot : ValueCertificate (g.shiftedPayoff x U root))
    (hroot : croot.value = 0) :
    root ≤ U y + C.fallbackCost x y := by
  obtain ⟨a', hjump, hcost⟩ := C.support_fallback x a y hy
  have hySelf : y ≠ some x :=
    ((g.mem_nonselfSupport x a y).mp hy).1
  exact g.fallback_root_upper_bound x a' y hySelf hjump
    (C.fallbackCost x y) hcost U root croot hroot

theorem LabelSettingCriterion.bucket_optimal_row_gap
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (η : ℝ) (hη : 0 < η)
    (hmargin : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a) (b : g.MaxAction x),
      2 * η ≤ g.cost x a b -
        ∑ y ∈ (g.nonselfSupport x a).erase z,
          g.transition x a b y * C.fallbackCost x y)
    (U : Option X → ℝ) (x : X)
    (cert : ValueCertificate
      (g.shiftedPayoff x U (U (some x))))
    (hzero : cert.value = 0)
    (a : g.MinAction x) (z : Option X)
    (hzSupport : z ∈ g.nonselfSupport x a)
    (hz : U (some x) - η < U z) :
    cert.minMix.prob a = 0 := by
  apply cert.zero_min_weight_of_positive_row _ hzero a
  intro b
  exact C.bucket_positive_shift η hη hmargin x a b z hzSupport
    (U (some x)) U
    (fun y hy _ => C.support_root_upper_bound x a y hy U
      (U (some x)) cert hzero)
    hz

theorem LabelSettingCriterion.restricted_support_root_upper
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (settled : Finset (Option X))
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (a : g.MinAction x) (y : Option X)
    (hySupport : y ∈ g.nonselfSupport x a)
    (hySettled : y ∈ settled)
    (U : Option X → ℝ) (root : ℝ)
    (croot : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root row.val))
    (hroot : croot.value = 0) :
    root ≤ U y + C.fallbackCost x y := by
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} := croot.minMix.nonempty
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let ctest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U (U y + C.fallbackCost x y) row.val) :=
    finiteGameCertificate _
  obtain ⟨a', hjump, hcost⟩ := C.support_fallback x a y hySupport
  have hySelf : y ≠ some x :=
    ((g.mem_nonselfSupport x a y).mp hySupport).1
  have heligible : g.nonselfSupport x a' ⊆ settled :=
    (g.fallback_support_subset x a' y hjump).trans
      (Finset.singleton_subset_iff.mpr hySettled)
  exact g.restricted_fallback_root_upper x settled a' heligible
    y hySelf hjump (C.fallbackCost x y) hcost U root
    ctest croot hroot

theorem LabelSettingCriterion.fallbackCost_pos
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x) (y : Option X)
    (hy : y ∈ g.nonselfSupport x a) :
    0 < C.fallbackCost x y := by
  obtain ⟨a', _, hcost⟩ := C.support_fallback x a y hy
  obtain ⟨b⟩ := g.maxNonempty x
  exact lt_of_lt_of_le (g.cost_pos x a' b) (hcost b)

theorem LabelSettingCriterion.exists_usable
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (settled : Finset (Option X)) (hterminal : none ∈ settled)
    (hunsettled : ∃ x, some x ∉ settled) :
    ∃ x, ∃ a : g.MinAction x,
      some x ∉ settled ∧ g.nonselfSupport x a ⊆ settled := by
  apply g.exists_usable_fallback C.fallbackGraph C.reachesTerminal
    (fun x y hxy => ?_) settled hterminal hunsettled
  obtain ⟨a, ha⟩ := C.fallbackAction x y hxy
  exact ⟨a, fun b => (ha b).1⟩

theorem LabelSettingCriterion.positive_shift
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x) (b : g.MaxAction x)
    (z : Option X) (hzSupport : z ∈ g.nonselfSupport x a)
    (ℓ : ℝ) (U : Option X → ℝ)
    (hother : ∀ y ∈ g.nonselfSupport x a,
      y ≠ z → ℓ ≤ U y + C.fallbackCost x y)
    (hz : ℓ ≤ U z) :
    0 < g.cost x a b +
      (∑ y, g.nonselfMass x a b y * U y) -
        (1 - g.transition x a b (some x)) * ℓ := by
  exact g.original_margin_positive_shift x a b z ℓ
    (C.fallbackCost x) U (C.margin x a z hzSupport b)
    hother hz

theorem LabelSettingCriterion.newly_usable_positive_shift
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x)
    (settled : Finset (Option X)) (z : Option X)
    (hnew : g.nonselfSupport x a ⊆ insert z settled)
    (hold : ¬g.nonselfSupport x a ⊆ settled)
    (ℓ : ℝ) (U : Option X → ℝ)
    (hsettled : ∀ y ∈ g.nonselfSupport x a,
      y ∈ settled → ℓ ≤ U y + C.fallbackCost x y)
    (hz : ℓ ≤ U z) :
    ∀ b, 0 < g.shiftedPayoff x U ℓ a b := by
  have hzSupport :=
    g.newly_usable_contains x a settled z hnew hold
  intro b
  apply C.positive_shift x a b z hzSupport ℓ U ?_ hz
  intro y hy hyz
  rcases Finset.mem_insert.mp (hnew hy) with hyEq | hySettled
  · exact False.elim (hyz hyEq)
  · exact hsettled y hy hySettled

theorem LabelSettingCriterion.old_witness_survives_settlement
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (settled : Finset (Option X)) (z : Option X)
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ insert z settled)]
    (Uold Unew : Option X → ℝ) (ℓ : ℝ)
    (cold : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x Uold ℓ row.val))
    (hcold : 0 ≤ cold.value)
    (cnew : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ insert z settled} =>
        g.shiftedPayoff x Unew ℓ row.val))
    (hagree : ∀ y ∈ settled, Uold y = Unew y)
    (hsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∈ settled → ℓ ≤ Unew y + C.fallbackCost x y)
    (hz : ℓ ≤ Unew z) :
    0 ≤ cnew.value := by
  apply cnew.nonneg_of_max_test _ cold.maxMix
  intro row
  by_cases hold : g.nonselfSupport x row.val ⊆ settled
  · have hEq :
        (∑ b, cold.maxMix.prob b *
          g.shiftedPayoff x Unew ℓ row.val b) =
        ∑ b, cold.maxMix.prob b *
          g.shiftedPayoff x Uold ℓ row.val b := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      exact (g.shiftedPayoff_eq_of_agree_on_support
        x row.val Uold Unew ℓ
        (fun y hy => hagree y (hold hy)) b).symm
    rw [hEq]
    exact hcold.trans (cold.max_bound ⟨row.val, hold⟩)
  · have hpos := C.newly_usable_positive_shift x row.val
        settled z row.property hold ℓ Unew
        (fun y hy hySettled => hsettled row.val y hy hySettled) hz
    apply Finset.sum_nonneg
    intro b _
    exact mul_nonneg (cold.maxMix.nonneg b) (le_of_lt (hpos b))

theorem LabelSettingCriterion.first_usable_value_nonnegative
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (settled : Finset (Option X)) (z : Option X)
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ insert z settled)]
    (U : Option X → ℝ) (ℓ : ℝ)
    (hnone : ∀ a : g.MinAction x,
      ¬g.nonselfSupport x a ⊆ settled)
    (cnew : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ insert z settled} =>
        g.shiftedPayoff x U ℓ row.val))
    (hsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∈ settled → ℓ ≤ U y + C.fallbackCost x y)
    (hz : ℓ ≤ U z) :
    0 ≤ cnew.value := by
  apply cnew.nonneg_of_entries
  intro row b
  exact le_of_lt (C.newly_usable_positive_shift x row.val
    settled z row.property (hnone row.val) ℓ U
    (fun y hy hySettled => hsettled row.val y hy hySettled) hz b)

theorem LabelSettingCriterion.excluded_row_positive
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (a : g.MinAction x)
    (settled : Finset (Option X))
    (hnot : ¬g.nonselfSupport x a ⊆ settled)
    (ℓ : ℝ) (U : Option X → ℝ)
    (hsettled : ∀ y ∈ g.nonselfSupport x a,
      y ∈ settled → ℓ ≤ U y + C.fallbackCost x y)
    (hunsettled : ∀ y ∈ g.nonselfSupport x a,
      y ∉ settled → ℓ ≤ U y) :
    ∀ b, 0 < g.cost x a b +
      (∑ y, g.nonselfMass x a b y * U y) -
        (1 - g.transition x a b (some x)) * ℓ := by
  have hex : ∃ z ∈ g.nonselfSupport x a, z ∉ settled := by
    by_contra h
    apply hnot
    intro y hy
    by_contra hys
    exact h ⟨y, hy, hys⟩
  obtain ⟨z, hzSupport, hzNot⟩ := hex
  have hzLower := hunsettled z hzSupport hzNot
  have hother : ∀ y ∈ g.nonselfSupport x a,
      y ≠ z → ℓ ≤ U y + C.fallbackCost x y := by
    intro y hy _
    by_cases hys : y ∈ settled
    · exact hsettled y hy hys
    · have hUy := hunsettled y hy hys
      have hd := C.fallbackCost_pos x a y hy
      linarith
  intro b
  exact C.positive_shift x a b z hzSupport ℓ U hother hzLower

theorem LabelSettingCriterion.full_bellman_from_restricted
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (settled : Finset (Option X))
    (U : Option X → ℝ) (u : ℝ)
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (restrictedCert : ValueCertificate
      (fun a : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U u a.val))
    (hzero : restrictedCert.value = 0)
    (hsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∈ settled → u ≤ U y + C.fallbackCost x y)
    (hunsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∉ settled → u ≤ U y) :
    ∃ fullCert : ValueCertificate (g.shiftedPayoff x U u),
      fullCert.value = 0 := by
  apply restricted_zero_extends (g.shiftedPayoff x U u)
    (fun a => g.nonselfSupport x a ⊆ settled)
    restrictedCert hzero
  intro a hnot b
  exact le_of_lt (C.excluded_row_positive x a settled hnot u U
    (fun y hy hys => hsettled a y hy hys)
    (fun y hy hys => hunsettled a y hy hys) b)

theorem LabelSettingCriterion.full_bellman_from_root_and_order
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (x : X) (settled : Finset (Option X))
    (U : Option X → ℝ) (root : ℝ)
    [DecidablePred (fun a : g.MinAction x =>
      g.nonselfSupport x a ⊆ settled)]
    (restrictedCert : ValueCertificate
      (fun a : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U root a.val))
    (hroot : restrictedCert.value = 0)
    (hunsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∉ settled → root ≤ U y) :
    ∃ fullCert : ValueCertificate (g.shiftedPayoff x U root),
      fullCert.value = 0 := by
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} :=
    restrictedCert.minMix.nonempty
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  apply C.full_bellman_from_restricted x settled U root
    restrictedCert hroot
  · intro a y hy hySettled
    exact C.restricted_support_root_upper x settled a y
      hy hySettled U root restrictedCert hroot
  · exact hunsettled

end MixedLabelSetting

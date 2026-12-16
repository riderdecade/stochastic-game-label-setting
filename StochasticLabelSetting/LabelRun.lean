import StochasticLabelSetting.StochasticGame
/-!
Finite selection step for the label-setting run. A usable unsettled state
has a certified restricted scalar root. The finite set of usable states
therefore has a state of least tentative label.
-/

namespace MixedLabelSetting

variable {X : Type*} [Fintype X] [DecidableEq X]

def StochasticGame.Usable (g : StochasticGame X)
    (settled : Finset (Option X)) (x : X) : Prop :=
  some x ∉ settled ∧
    ∃ a : g.MinAction x, g.nonselfSupport x a ⊆ settled

noncomputable def StochasticGame.usableStates (g : StochasticGame X)
    (settled : Finset (Option X)) : Finset X := by
  classical
  exact Finset.univ.filter (g.Usable settled)

theorem LabelSettingCriterion.usableStates_nonempty
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (settled : Finset (Option X))
    (hterminal : none ∈ settled)
    (hunsettled : ∃ x, some x ∉ settled) :
    (g.usableStates settled).Nonempty := by
  classical
  obtain ⟨x, a, hx, ha⟩ :=
    C.exists_usable settled hterminal hunsettled
  refine ⟨x, ?_⟩
  simp only [StochasticGame.usableStates, Finset.mem_filter,
    Finset.mem_univ, true_and, StochasticGame.Usable]
  exact ⟨hx, ⟨a, ha⟩⟩

noncomputable def StochasticGame.usableRoot
    (g : StochasticGame X) (settled : Finset (Option X))
    (U : Option X → ℝ) (x : X) (h : g.Usable settled x) : ℝ := by
  classical
  exact Classical.choose (g.restricted_root_exists x settled
    (Classical.choose h.2) (Classical.choose_spec h.2) U)

theorem StochasticGame.usableRoot_certificate
    (g : StochasticGame X) (settled : Finset (Option X))
    (U : Option X → ℝ) (x : X) (h : g.Usable settled x) :
    ∃ cert : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U (g.usableRoot settled U x h) row.val),
      cert.value = 0 := by
  classical
  unfold StochasticGame.usableRoot
  exact Classical.choose_spec
    (g.restricted_root_exists x settled
      (Classical.choose h.2) (Classical.choose_spec h.2) U)

noncomputable def StochasticGame.tentativeRoot
    (g : StochasticGame X) (settled : Finset (Option X))
    (U : Option X → ℝ) (x : X) : ℝ := by
  classical
  exact if h : g.Usable settled x then g.usableRoot settled U x h else 0

theorem StochasticGame.tentativeRoot_certificate
    (g : StochasticGame X) (settled : Finset (Option X))
    (U : Option X → ℝ) (x : X) (h : g.Usable settled x) :
    ∃ cert : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x U (g.tentativeRoot settled U x) row.val),
      cert.value = 0 := by
  classical
  have hEq : g.tentativeRoot settled U x =
      g.usableRoot settled U x h := by
    simp [StochasticGame.tentativeRoot, h]
  rw [hEq]
  exact g.usableRoot_certificate settled U x h

theorem StochasticGame.tentativeRoot_nonnegative
    (g : StochasticGame X) (settled : Finset (Option X))
    (U : Option X → ℝ) (hU : ∀ y, 0 ≤ U y)
    (x : X) (h : g.Usable settled x) :
    0 ≤ g.tentativeRoot settled U x := by
  classical
  obtain ⟨cert, hzero⟩ :=
    g.tentativeRoot_certificate settled U x h
  exact g.restricted_root_nonnegative x settled U hU
    (g.tentativeRoot settled U x) cert hzero

theorem LabelSettingCriterion.exists_least_usable_root
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (settled : Finset (Option X))
    (hterminal : none ∈ settled)
    (hunsettled : ∃ x, some x ∉ settled)
    (U : Option X → ℝ) :
    ∃ x : X, g.Usable settled x ∧
      (∀ y : X, g.Usable settled y →
        g.tentativeRoot settled U x ≤ g.tentativeRoot settled U y) ∧
      ∃ cert : ValueCertificate
        (fun row : {a : g.MinAction x //
          g.nonselfSupport x a ⊆ settled} =>
          g.shiftedPayoff x U (g.tentativeRoot settled U x) row.val),
        cert.value = 0 := by
  classical
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image
    (g.usableStates settled) (g.tentativeRoot settled U)
    (C.usableStates_nonempty settled hterminal hunsettled)
  have hxUsable : g.Usable settled x := by
    simpa [StochasticGame.usableStates] using hx
  refine ⟨x, hxUsable, ?_, g.tentativeRoot_certificate settled U x hxUsable⟩
  intro y hy
  apply hmin
  simpa [StochasticGame.usableStates] using hy

theorem LabelSettingCriterion.min_label_le_settled_successor_fallback
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (settled : Finset (Option X)) (U : Option X → ℝ) (ℓ : ℝ)
    (hmin : ∀ x : X, g.Usable settled x →
      ℓ ≤ g.tentativeRoot settled U x)
    (x : X) (hx : some x ∉ settled)
    (a : g.MinAction x) (y : Option X)
    (hy : y ∈ g.nonselfSupport x a) (hySettled : y ∈ settled) :
    ℓ ≤ U y + C.fallbackCost x y := by
  classical
  obtain ⟨a', hjump, _⟩ := C.support_fallback x a y hy
  have heligible : g.nonselfSupport x a' ⊆ settled :=
    (g.fallback_support_subset x a' y hjump).trans
      (Finset.singleton_subset_iff.mpr hySettled)
  have huse : g.Usable settled x := ⟨hx, ⟨a', heligible⟩⟩
  obtain ⟨cert, hzero⟩ :=
    g.tentativeRoot_certificate settled U x huse
  exact (hmin x huse).trans
    (C.restricted_support_root_upper x settled a y hy hySettled
      U (g.tentativeRoot settled U x) cert hzero)

theorem LabelSettingCriterion.tentativeRoot_monotone_after_settlement
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (settled : Finset (Option X)) (Uold Unew : Option X → ℝ)
    (z : Option X) (ℓ : ℝ)
    (hmin : ∀ x : X, g.Usable settled x →
      ℓ ≤ g.tentativeRoot settled Uold x)
    (hagree : ∀ y ∈ settled, Uold y = Unew y)
    (hz : ℓ ≤ Unew z)
    (x : X) (hnew : g.Usable (insert z settled) x) :
    ℓ ≤ g.tentativeRoot (insert z settled) Unew x := by
  classical
  let newroot := g.tentativeRoot (insert z settled) Unew x
  obtain ⟨cnewRoot, hnewZero⟩ :=
    g.tentativeRoot_certificate (insert z settled) Unew x hnew
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ insert z settled} :=
    cnewRoot.minMix.nonempty
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let cnewTest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ insert z settled} =>
        g.shiftedPayoff x Unew ℓ row.val) :=
    finiteGameCertificate _
  have hx : some x ∉ settled := by
    intro hxOld
    exact hnew.1 (Finset.mem_insert_of_mem hxOld)
  have hsettled (a : g.MinAction x) (y : Option X)
      (hy : y ∈ g.nonselfSupport x a) (hySettled : y ∈ settled) :
      ℓ ≤ Unew y + C.fallbackCost x y := by
    have hbound := C.min_label_le_settled_successor_fallback
      settled Uold ℓ hmin x hx a y hy hySettled
    rw [← hagree y hySettled]
    exact hbound
  have hnewValue : 0 ≤ cnewTest.value := by
    by_cases hOldUse : g.Usable settled x
    · obtain ⟨cOldRoot, hOldZero⟩ :=
        g.tentativeRoot_certificate settled Uold x hOldUse
      letI : Nonempty {a : g.MinAction x //
          g.nonselfSupport x a ⊆ settled} :=
        cOldRoot.minMix.nonempty
      let cOldTest : ValueCertificate
          (fun row : {a : g.MinAction x //
            g.nonselfSupport x a ⊆ settled} =>
            g.shiftedPayoff x Uold ℓ row.val) :=
        finiteGameCertificate _
      have hOldValue : 0 ≤ cOldTest.value :=
        g.restricted_test_value_nonnegative_of_le_root
          x settled Uold ℓ (g.tentativeRoot settled Uold x)
          (hmin x hOldUse) cOldTest cOldRoot hOldZero
      exact C.old_witness_survives_settlement x settled z
        Uold Unew ℓ cOldTest hOldValue cnewTest hagree
        hsettled hz
    · have hnone (a : g.MinAction x) :
          ¬g.nonselfSupport x a ⊆ settled := by
        intro ha
        exact hOldUse ⟨hx, ⟨a, ha⟩⟩
      exact C.first_usable_value_nonnegative x settled z
        Unew ℓ hnone cnewTest hsettled hz
  exact g.restricted_test_le_root_of_nonnegative_value
    x (insert z settled) Unew ℓ newroot
    cnewTest cnewRoot hnewValue hnewZero

structure RunState (g : StochasticGame X) where
  settled : Finset (Option X)
  label : Option X → ℝ
  lower : ℝ
  terminal : none ∈ settled
  terminal_zero : label none = 0
  label_nonneg : ∀ y, 0 ≤ label y
  settled_le_lower : ∀ y ∈ settled, label y ≤ lower
  lower_le_usable : ∀ x, g.Usable settled x →
    lower ≤ g.tentativeRoot settled label x

noncomputable def RunState.initial (g : StochasticGame X) :
    RunState g where
  settled := {none}
  label := fun _ => 0
  lower := 0
  terminal := by simp
  terminal_zero := rfl
  label_nonneg := fun _ => le_refl 0
  settled_le_lower := by intro y _; exact le_refl 0
  lower_le_usable := by
    intro x hx
    exact g.tentativeRoot_nonnegative {none} (fun _ => 0)
      (fun _ => le_refl 0) x hx

theorem LabelSettingCriterion.exists_RunState_step
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (s : RunState g)
    (hunsettled : ∃ x, some x ∉ s.settled) :
    ∃ s' : RunState g,
      s.settled ⊂ s'.settled ∧
      (∀ y ∈ s.settled, s'.label y = s.label y) ∧
      s.lower ≤ s'.lower ∧
      ∃ x : X, g.Usable s.settled x ∧
        (∀ y : X, g.Usable s.settled y →
          g.tentativeRoot s.settled s.label x ≤
            g.tentativeRoot s.settled s.label y) ∧
        s'.settled = insert (some x) s.settled ∧
        s'.label = Function.update s.label (some x)
          (g.tentativeRoot s.settled s.label x) ∧
        s'.lower = g.tentativeRoot s.settled s.label x := by
  classical
  obtain ⟨x, hx, hmin, _⟩ :=
    C.exists_least_usable_root s.settled s.terminal hunsettled s.label
  let ℓ := g.tentativeRoot s.settled s.label x
  let Snew := insert (some x) s.settled
  let Unew := Function.update s.label (some x) ℓ
  have hℓ : s.lower ≤ ℓ := s.lower_le_usable x hx
  have hℓnonneg : 0 ≤ ℓ :=
    g.tentativeRoot_nonnegative s.settled s.label
      s.label_nonneg x hx
  have hpreserve (y : Option X) (hy : y ∈ s.settled) :
      Unew y = s.label y := by
    have hyx : y ≠ some x := by
      intro heq
      exact hx.1 (heq ▸ hy)
    simp [Unew, hyx]
  have hnewNonneg (y : Option X) : 0 ≤ Unew y := by
    by_cases hy : y = some x
    · subst y
      simpa [Unew] using hℓnonneg
    · simpa [Unew, hy] using s.label_nonneg y
  have hnewLower (y : Option X) (hy : y ∈ Snew) :
      Unew y ≤ ℓ := by
    rcases Finset.mem_insert.mp hy with hyx | hyS
    · subst y
      simp [Unew]
    · rw [hpreserve y hyS]
      exact (s.settled_le_lower y hyS).trans hℓ
  have hnewUsable (y : X) (hy : g.Usable Snew y) :
      ℓ ≤ g.tentativeRoot Snew Unew y := by
    exact C.tentativeRoot_monotone_after_settlement
      s.settled s.label Unew (some x) ℓ hmin
      (fun w hw => (hpreserve w hw).symm)
      (by simp [Unew]) y hy
  let s' : RunState g := {
    settled := Snew
    label := Unew
    lower := ℓ
    terminal := Finset.mem_insert_of_mem s.terminal
    terminal_zero := by
      have hne : (none : Option X) ≠ some x := by simp
      simpa [Unew, hne] using s.terminal_zero
    label_nonneg := hnewNonneg
    settled_le_lower := hnewLower
    lower_le_usable := hnewUsable
  }
  refine ⟨s', ?_, ?_, hℓ, x, hx, hmin, rfl, rfl, rfl⟩
  · exact Finset.ssubset_insert hx.1
  · intro y hy
    exact hpreserve y hy

def LabelSettingCriterion.RunStep {g : StochasticGame X}
    (C : LabelSettingCriterion g) (s t : RunState g) : Prop :=
  ∃ x : X, g.Usable s.settled x ∧
    (∀ y : X, g.Usable s.settled y →
      g.tentativeRoot s.settled s.label x ≤
        g.tentativeRoot s.settled s.label y) ∧
    t.settled = insert (some x) s.settled ∧
    t.label = Function.update s.label (some x)
      (g.tentativeRoot s.settled s.label x) ∧
    t.lower = g.tentativeRoot s.settled s.label x

theorem LabelSettingCriterion.exists_RunStep
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (s : RunState g)
    (hunsettled : ∃ x, some x ∉ s.settled) :
    ∃ t : RunState g, C.RunStep s t := by
  obtain ⟨t, _, _, _, x, hx, hmin, hS, hU, hL⟩ :=
    C.exists_RunState_step s hunsettled
  exact ⟨t, x, hx, hmin, hS, hU, hL⟩

def RunState.remaining {g : StochasticGame X} (s : RunState g) : ℕ :=
  ((Finset.univ : Finset (Option X)) \ s.settled).card

theorem LabelSettingCriterion.RunStep.remaining_lt
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g} (h : C.RunStep s t) :
    t.remaining < s.remaining := by
  rcases h with ⟨x, hx, _, hS, _, _⟩
  change ((Finset.univ : Finset (Option X)) \ t.settled).card <
    ((Finset.univ : Finset (Option X)) \ s.settled).card
  rw [hS, Finset.sdiff_insert]
  exact Finset.card_erase_lt_of_mem
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx.1⟩)

theorem LabelSettingCriterion.RunStep.settled_subset
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g} (h : C.RunStep s t) :
    s.settled ⊆ t.settled := by
  rcases h with ⟨x, _, _, hS, _, _⟩
  rw [hS]
  exact Finset.subset_insert (some x) s.settled

theorem LabelSettingCriterion.RunStep.label_eq_on_settled
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g} (h : C.RunStep s t)
    (y : Option X) (hy : y ∈ s.settled) :
    t.label y = s.label y := by
  rcases h with ⟨x, hx, _, _, hU, _⟩
  have hyx : y ≠ some x := by
    intro heq
    exact hx.1 (heq ▸ hy)
  rw [hU]
  simp [hyx]

theorem LabelSettingCriterion.RunStep.lower_le
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g} (h : C.RunStep s t) :
    s.lower ≤ t.lower := by
  rcases h with ⟨x, hx, _, _, _, hL⟩
  rw [hL]
  exact s.lower_le_usable x hx

theorem LabelSettingCriterion.RunPath.lower_le
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g}
    (h : Relation.ReflTransGen C.RunStep s t) :
    s.lower ≤ t.lower := by
  refine Relation.ReflTransGen.head_induction_on h le_rfl ?_
  intro b c hab _ ih
  exact (LabelSettingCriterion.RunStep.lower_le C hab).trans ih

theorem LabelSettingCriterion.RunPath.settled_subset
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g}
    (h : Relation.ReflTransGen C.RunStep s t) :
    s.settled ⊆ t.settled := by
  refine Relation.ReflTransGen.head_induction_on h (Finset.Subset.rfl) ?_
  intro b c hab _ ih
  exact (LabelSettingCriterion.RunStep.settled_subset C hab).trans ih

theorem LabelSettingCriterion.RunPath.label_eq_on_settled
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g}
    (h : Relation.ReflTransGen C.RunStep s t)
    (y : Option X) (hy : y ∈ s.settled) :
    t.label y = s.label y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hab _ ih =>
      rw [ih (LabelSettingCriterion.RunStep.settled_subset C hab hy)]
      exact LabelSettingCriterion.RunStep.label_eq_on_settled C hab y hy

theorem LabelSettingCriterion.RunPath.newly_settled_label_ge_lower
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g}
    (h : Relation.ReflTransGen C.RunStep s t) :
    ∀ y : Option X, y ∈ t.settled → y ∉ s.settled →
      s.lower ≤ t.label y := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · intro y hyFinal hyOld
    exact False.elim (hyOld hyFinal)
  · intro b c hab htail ih y hyFinal hyOld
    rcases hab with ⟨x, hx, hmin, hS, hU, hL⟩
    have hstep : C.RunStep b c :=
      ⟨x, hx, hmin, hS, hU, hL⟩
    have hlower := LabelSettingCriterion.RunStep.lower_le C hstep
    by_cases hyMiddle : y ∈ c.settled
    · have hyNew : y = some x := by
        rw [hS] at hyMiddle
        rcases Finset.mem_insert.mp hyMiddle with hEq | hMem
        · exact hEq
        · exact False.elim (hyOld hMem)
      have hp := LabelSettingCriterion.RunPath.label_eq_on_settled
        C htail y hyMiddle
      rw [hp, hU, hyNew, Function.update_self, ← hL]
      exact hlower
    · exact hlower.trans (ih y hyFinal hyMiddle)

theorem LabelSettingCriterion.RunPath.exists_step_settling
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    {s t : RunState g}
    (h : Relation.ReflTransGen C.RunStep s t) :
    ∀ x : X, some x ∉ s.settled → some x ∈ t.settled →
      ∃ u v : RunState g,
        Relation.ReflTransGen C.RunStep s u ∧
        C.RunStep u v ∧
        Relation.ReflTransGen C.RunStep v t ∧
        some x ∉ u.settled ∧ some x ∈ v.settled := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · intro x hxOld hxFinal
    exact False.elim (hxOld hxFinal)
  · intro b c hab htail ih x hxOld hxFinal
    by_cases hxMiddle : some x ∈ c.settled
    · exact ⟨b, c, Relation.ReflTransGen.refl, hab, htail,
        hxOld, hxMiddle⟩
    · obtain ⟨u, v, hprefix, hstep, hsuffix, hxU, hxV⟩ :=
        ih x hxMiddle hxFinal
      exact ⟨u, v, Relation.ReflTransGen.head hab hprefix,
        hstep, hsuffix, hxU, hxV⟩

def RunState.Complete {g : StochasticGame X} (s : RunState g) : Prop :=
  ∀ x : X, some x ∈ s.settled

theorem LabelSettingCriterion.exists_complete_run_from
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (s : RunState g) :
    ∃ t : RunState g,
      Relation.ReflTransGen C.RunStep s t ∧ t.Complete := by
  induction s using (measure (fun s : RunState g => s.remaining)).wf.induction with
  | h s ih =>
      by_cases hdone : s.Complete
      · exact ⟨s, Relation.ReflTransGen.refl, hdone⟩
      · have hunsettled : ∃ x : X, some x ∉ s.settled := by
          simpa [RunState.Complete] using hdone
        obtain ⟨t, hstep⟩ := C.exists_RunStep s hunsettled
        obtain ⟨u, hpath, hu⟩ :=
          ih t (LabelSettingCriterion.RunStep.remaining_lt C hstep)
        exact ⟨u, (Relation.ReflTransGen.single hstep).trans hpath, hu⟩

theorem LabelSettingCriterion.exists_complete_run
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ t : RunState g,
      Relation.ReflTransGen C.RunStep (RunState.initial g) t ∧
      t.Complete :=
  C.exists_complete_run_from (RunState.initial g)

theorem LabelSettingCriterion.complete_run_bellman
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (t : RunState g)
    (hpath : Relation.ReflTransGen C.RunStep (RunState.initial g) t)
    (hdone : t.Complete)
    (x : X) :
    ∃ cert : ValueCertificate
      (g.shiftedPayoff x t.label (t.label (some x))),
      cert.value = 0 := by
  classical
  have hxInitial : some x ∉ (RunState.initial g).settled := by
    simp [RunState.initial]
  obtain ⟨u, v, _, hstep, hsuffix, hxU, hxV⟩ :=
    LabelSettingCriterion.RunPath.exists_step_settling
      C hpath x hxInitial (hdone x)
  obtain ⟨w, hwUse, hmin, hS, hU, hL⟩ := hstep
  have hwx : w = x := by
    have hxInsert : some x ∈ insert (some w) u.settled := by
      rw [← hS]
      exact hxV
    rcases Finset.mem_insert.mp hxInsert with hEq | hOld
    · exact Option.some.inj hEq.symm
    · exact False.elim (hxU hOld)
  subst w
  let ℓ := g.tentativeRoot u.settled u.label x
  have hstep : C.RunStep u v :=
    ⟨x, hwUse, hmin, hS, hU, hL⟩
  have hpost : Relation.ReflTransGen C.RunStep u t :=
    (Relation.ReflTransGen.single hstep).trans hsuffix
  have hroot : t.label (some x) = ℓ := by
    calc
      t.label (some x) = v.label (some x) :=
        LabelSettingCriterion.RunPath.label_eq_on_settled
          C hsuffix (some x) hxV
      _ = ℓ := by
        rw [hU]
        simp [ℓ]
  obtain ⟨cold, hcold⟩ :=
    g.tentativeRoot_certificate u.settled u.label x hwUse
  have hmatrix :
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ u.settled} =>
        g.shiftedPayoff x t.label ℓ row.val) =
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ u.settled} =>
        g.shiftedPayoff x u.label ℓ row.val) := by
    funext row b
    exact (g.shiftedPayoff_eq_of_agree_on_support
      x row.val u.label t.label ℓ
      (fun y hy =>
        (LabelSettingCriterion.RunPath.label_eq_on_settled
          C hpost y (row.property hy)).symm)
      b).symm
  have hentry (row : {a : g.MinAction x //
      g.nonselfSupport x a ⊆ u.settled}) (b : g.MaxAction x) :
      g.shiftedPayoff x t.label ℓ row.val b =
        g.shiftedPayoff x u.label ℓ row.val b :=
    congrFun (congrFun hmatrix row) b
  let cfinal : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ u.settled} =>
        g.shiftedPayoff x t.label ℓ row.val) := {
    value := cold.value
    minMix := cold.minMix
    maxMix := cold.maxMix
    min_bound := by
      intro b
      simpa only [hentry] using cold.min_bound b
    max_bound := by
      intro row
      simpa only [hentry] using cold.max_bound row
  }
  have hcfinal : cfinal.value = 0 := hcold
  have hunsettled : ∀ a y, y ∈ g.nonselfSupport x a →
      y ∉ u.settled → ℓ ≤ t.label y := by
    intro a y hy hyU
    have hySelf : y ≠ some x :=
      ((g.mem_nonselfSupport x a y).mp hy).1
    have hyV : y ∉ v.settled := by
      rw [hS]
      intro hyInsert
      rcases Finset.mem_insert.mp hyInsert with hyEq | hyOld
      · exact hySelf hyEq
      · exact hyU hyOld
    have hyT : y ∈ t.settled := by
      cases y with
      | none => exact t.terminal
      | some y => exact hdone y
    have hge := LabelSettingCriterion.RunPath.newly_settled_label_ge_lower
      C hsuffix y hyT hyV
    simpa [hL, ℓ] using hge
  obtain ⟨cert, hcert⟩ :=
    C.full_bellman_from_root_and_order x u.settled
      t.label ℓ cfinal hcfinal hunsettled
  rw [hroot]
  exact ⟨cert, hcert⟩

theorem LabelSettingCriterion.exists_global_bellman_labels
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ U : Option X → ℝ,
      U none = 0 ∧
      (∀ y, 0 ≤ U y) ∧
      ∀ x : X, ∃ cert : ValueCertificate
        (g.shiftedPayoff x U (U (some x))),
        cert.value = 0 := by
  obtain ⟨t, hpath, hdone⟩ := C.exists_complete_run
  exact ⟨t.label, t.terminal_zero, t.label_nonneg,
    fun x => C.complete_run_bellman t hpath hdone x⟩

end MixedLabelSetting

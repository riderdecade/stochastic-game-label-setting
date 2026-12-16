import StochasticLabelSetting.LabelRun
/-!
Finite-horizon semantics for the stochastic game. The history type
is arbitrary: it may record every state, action, and observation. Policies
can depend on that history at every step. The kernel sums remain finite.
-/

namespace MixedLabelSetting

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Type*}

abbrev MinHistoryPolicy (g : StochasticGame X) (H : Type*) :=
  H → (x : X) → Mix (g.MinAction x)

abbrev MaxHistoryPolicy (g : StochasticGame X) (H : Type*) :=
  H → (x : X) → Mix (g.MaxAction x)

abbrev HistoryUpdate (g : StochasticGame X) (H : Type*) :=
  H → (x : X) → g.MinAction x → g.MaxAction x → Option X → H

noncomputable def StochasticGame.nextExpectation (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F : H → Option X → ℝ) (h : H) (x : X) : ℝ :=
  ∑ a, (σ h x).prob a *
    ∑ b, (τ h x).prob b *
      ∑ y, g.transition x a b y * F (advance h x a b y) y

noncomputable def StochasticGame.expectedStageCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (x : X) : ℝ :=
  ∑ a, (σ h x).prob a *
    ∑ b, (τ h x).prob b * g.cost x a b

noncomputable def StochasticGame.horizonCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) : ℕ → H → Option X → ℝ
  | 0, _, _ => 0
  | n + 1, _, none => 0
  | n + 1, h, some x =>
      g.expectedStageCost σ τ h x +
        g.nextExpectation σ τ advance
          (g.horizonCost σ τ advance n) h x

noncomputable def StochasticGame.horizonSurvival (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) : ℕ → H → Option X → ℝ
  | 0, _, none => 0
  | 0, _, some _ => 1
  | n + 1, _, none => 0
  | n + 1, h, some x =>
      g.nextExpectation σ τ advance
        (g.horizonSurvival σ τ advance n) h x

noncomputable def StochasticGame.horizonPotential (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (U : Option X → ℝ) :
    ℕ → H → Option X → ℝ
  | 0, _, y => U y
  | n + 1, _, none => U none
  | n + 1, h, some x =>
      g.nextExpectation σ τ advance
        (g.horizonPotential σ τ advance U n) h x

theorem StochasticGame.fullLabelExpectation_eq_nonself
    (g : StochasticGame X) (x : X)
    (a : g.MinAction x) (b : g.MaxAction x)
    (U : Option X → ℝ) :
    (∑ y, g.transition x a b y * U y) =
      g.transition x a b (some x) * U (some x) +
        ∑ y, g.nonselfMass x a b y * U y := by
  classical
  let self : Option X := some x
  have hsplit :
      (∑ y ∈ Finset.univ.erase self,
        g.transition x a b y * U y) +
      g.transition x a b self * U self =
      ∑ y, g.transition x a b y * U y :=
    Finset.sum_erase_add Finset.univ _ (Finset.mem_univ self)
  have hmass : (∑ y, g.nonselfMass x a b y * U y) =
      ∑ y ∈ Finset.univ.erase self,
        g.transition x a b y * U y := by
    calc
      (∑ y, g.nonselfMass x a b y * U y) =
          (∑ y ∈ Finset.univ.erase self,
            g.nonselfMass x a b y * U y) +
            g.nonselfMass x a b self * U self :=
        (Finset.sum_erase_add Finset.univ _
          (Finset.mem_univ self)).symm
      _ = ∑ y ∈ Finset.univ.erase self,
          g.transition x a b y * U y := by
        have hself : g.nonselfMass x a b self = 0 := by
          simp [StochasticGame.nonselfMass, self]
        rw [hself, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro y hy
        have hne : y ≠ self := (Finset.mem_erase.mp hy).1
        simp [StochasticGame.nonselfMass, self, hne]
  rw [hmass]
  dsimp [self] at hsplit ⊢
  linarith

theorem StochasticGame.shiftedPayoff_eq_fullLabelResidual
    (g : StochasticGame X) (x : X)
    (a : g.MinAction x) (b : g.MaxAction x)
    (U : Option X → ℝ) :
    g.shiftedPayoff x U (U (some x)) a b =
      g.cost x a b +
        (∑ y, g.transition x a b y * U y) - U (some x) := by
  have hsplit := g.fullLabelExpectation_eq_nonself x a b U
  dsimp [StochasticGame.shiftedPayoff]
  linarith

theorem StochasticGame.nextExpectation_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F : H → Option X → ℝ)
    (hF : ∀ h y, 0 ≤ F h y) (h : H) (x : X) :
    0 ≤ g.nextExpectation σ τ advance F h x := by
  unfold StochasticGame.nextExpectation
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg ((σ h x).nonneg a)
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg ((τ h x).nonneg b)
  apply Finset.sum_nonneg
  intro y _
  exact mul_nonneg (g.transition_nonneg x a b y)
    (hF (advance h x a b y) y)

theorem StochasticGame.nextExpectation_mono (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F G : H → Option X → ℝ)
    (hFG : ∀ h y, F h y ≤ G h y)
    (h : H) (x : X) :
    g.nextExpectation σ τ advance F h x ≤
      g.nextExpectation σ τ advance G h x := by
  unfold StochasticGame.nextExpectation
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ((σ h x).nonneg a)
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left _ ((τ h x).nonneg b)
  apply Finset.sum_le_sum
  intro y _
  exact mul_le_mul_of_nonneg_left
    (hFG (advance h x a b y) y)
    (g.transition_nonneg x a b y)

theorem StochasticGame.nextExpectation_add (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F G : H → Option X → ℝ) (h : H) (x : X) :
    g.nextExpectation σ τ advance (fun h y => F h y + G h y) h x =
      g.nextExpectation σ τ advance F h x +
        g.nextExpectation σ τ advance G h x := by
  unfold StochasticGame.nextExpectation
  simp only [mul_add, Finset.sum_add_distrib]

private theorem weighted_sum_const_mul {α : Type*} [Fintype α]
    (w f : α → ℝ) (c : ℝ) :
    (∑ a, w a * (c * f a)) = c * ∑ a, w a * f a := by
  calc
    _ = ∑ a, c * (w a * f a) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [Finset.mul_sum]

theorem StochasticGame.nextExpectation_const_mul (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (F : H → Option X → ℝ) (c : ℝ) (h : H) (x : X) :
    g.nextExpectation σ τ advance (fun h y => c * F h y) h x =
      c * g.nextExpectation σ τ advance F h x := by
  unfold StochasticGame.nextExpectation
  simp only [weighted_sum_const_mul]

theorem StochasticGame.expectedStageCost_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (h : H) (x : X) :
    0 ≤ g.expectedStageCost σ τ h x := by
  unfold StochasticGame.expectedStageCost
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg ((σ h x).nonneg a)
  apply Finset.sum_nonneg
  intro b _
  exact mul_nonneg ((τ h x).nonneg b)
    (le_of_lt (g.cost_pos x a b))

theorem StochasticGame.exists_uniform_positive_cost (g : StochasticGame X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x a b, δ ≤ g.cost x a b := by
  classical
  by_cases hX : Nonempty X
  · let x₀ : X := Classical.choice hX
    let a₀ : g.MinAction x₀ := Classical.choice (g.minNonempty x₀)
    let b₀ : g.MaxAction x₀ := Classical.choice (g.maxNonempty x₀)
    let T := Σ x, g.MinAction x × g.MaxAction x
    letI : Fintype T := inferInstance
    letI : Nonempty T := ⟨⟨x₀, a₀, b₀⟩⟩
    obtain ⟨t, ht⟩ := Finite.exists_min
      (fun t : T => g.cost t.1 t.2.1 t.2.2)
    exact ⟨g.cost t.1 t.2.1 t.2.2,
      g.cost_pos t.1 t.2.1 t.2.2,
      fun x a b => ht ⟨x, a, b⟩⟩
  · exact ⟨1, by norm_num, fun x _ _ => False.elim (hX ⟨x⟩)⟩

theorem StochasticGame.expectedStageCost_ge (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (δ : ℝ) (hδ : ∀ x a b, δ ≤ g.cost x a b)
    (h : H) (x : X) : δ ≤ g.expectedStageCost σ τ h x := by
  have hconst : expected (fun _ : g.MinAction x =>
      fun _ : g.MaxAction x => δ) (σ h x) (τ h x) = δ := by
    unfold expected
    simp only [← Finset.sum_mul, (σ h x).sum_one,
      (τ h x).sum_one, one_mul]
  have hmono := expected_mono
    (fun _ : g.MinAction x => fun _ : g.MaxAction x => δ)
    (g.cost x) (σ h x) (τ h x) (fun a b => hδ x a b)
  rw [hconst, expected_rows] at hmono
  exact hmono

theorem StochasticGame.horizonCost_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) :
    ∀ n h y, 0 ≤ g.horizonCost σ τ advance n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      simp [StochasticGame.horizonCost]
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonCost]
      | some x =>
          change 0 ≤ g.expectedStageCost σ τ h x +
            g.nextExpectation σ τ advance
              (g.horizonCost σ τ advance n) h x
          exact add_nonneg (g.expectedStageCost_nonneg σ τ h x)
            (g.nextExpectation_nonneg σ τ advance
              (g.horizonCost σ τ advance n) ih h x)

theorem StochasticGame.horizonCost_mono (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) :
    ∀ n h y,
      g.horizonCost σ τ advance n h y ≤
        g.horizonCost σ τ advance (n + 1) h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      simp only [StochasticGame.horizonCost]
      exact g.horizonCost_nonneg σ τ advance 1 h y
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonCost]
      | some x =>
          change g.expectedStageCost σ τ h x +
              g.nextExpectation σ τ advance
                (g.horizonCost σ τ advance n) h x ≤
            g.expectedStageCost σ τ h x +
              g.nextExpectation σ τ advance
                (g.horizonCost σ τ advance (n + 1)) h x
          exact add_le_add_right
            (g.nextExpectation_mono σ τ advance _ _ ih h x) _

theorem StochasticGame.horizonSurvival_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) :
    ∀ n h y, 0 ≤ g.horizonSurvival σ τ advance n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      cases y <;> simp [StochasticGame.horizonSurvival]
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonSurvival]
      | some x =>
          change 0 ≤ g.nextExpectation σ τ advance
            (g.horizonSurvival σ τ advance n) h x
          exact g.nextExpectation_nonneg σ τ advance _ ih h x

theorem StochasticGame.nextExpectation_one (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (x : X) :
    g.nextExpectation σ τ advance (fun _ _ => 1) h x = 1 := by
  unfold StochasticGame.nextExpectation
  simp_rw [mul_one, g.transition_total]
  simp only [mul_one, ← Finset.sum_mul]
  rw [(τ h x).sum_one, (σ h x).sum_one]
  ring

theorem StochasticGame.horizonSurvival_le_one (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) :
    ∀ n h y, g.horizonSurvival σ τ advance n h y ≤ 1 := by
  intro n
  induction n with
  | zero =>
      intro h y
      cases y <;> simp [StochasticGame.horizonSurvival]
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonSurvival]
      | some x =>
          change g.nextExpectation σ τ advance
            (g.horizonSurvival σ τ advance n) h x ≤ 1
          rw [← g.nextExpectation_one σ τ advance h x]
          exact g.nextExpectation_mono σ τ advance _ _ ih h x

theorem StochasticGame.survival_weight_le_horizonCost
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (δ : ℝ) (hδpos : 0 < δ)
    (hδ : ∀ x a b, δ ≤ g.cost x a b) :
    ∀ (n : ℕ) h y,
      δ * (n : ℝ) * g.horizonSurvival σ τ advance n h y ≤
        g.horizonCost σ τ advance n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      simpa using g.horizonCost_nonneg σ τ advance 0 h y
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonSurvival,
          StochasticGame.horizonCost]
      | some x =>
          have hnext :
              δ * (n : ℝ) * g.nextExpectation σ τ advance
                  (g.horizonSurvival σ τ advance n) h x ≤
                g.nextExpectation σ τ advance
                  (g.horizonCost σ τ advance n) h x := by
            rw [← g.nextExpectation_const_mul]
            exact g.nextExpectation_mono σ τ advance _ _ ih h x
          have hstage := g.expectedStageCost_ge σ τ δ hδ h x
          have hsurv := g.horizonSurvival_le_one σ τ advance (n + 1) h (some x)
          have hδnonneg : 0 ≤ δ := le_of_lt hδpos
          change δ * ((n + 1 : ℕ) : ℝ) *
              g.nextExpectation σ τ advance
                (g.horizonSurvival σ τ advance n) h x ≤
            g.expectedStageCost σ τ h x +
              g.nextExpectation σ τ advance
                (g.horizonCost σ τ advance n) h x
          change g.nextExpectation σ τ advance
            (g.horizonSurvival σ τ advance n) h x ≤ 1 at hsurv
          have hlow : δ * g.nextExpectation σ τ advance
              (g.horizonSurvival σ τ advance n) h x ≤ δ := by
            nlinarith [mul_nonneg hδnonneg (sub_nonneg.mpr hsurv)]
          calc
            δ * ((n + 1 : ℕ) : ℝ) *
                g.nextExpectation σ τ advance
                  (g.horizonSurvival σ τ advance n) h x =
              δ * g.nextExpectation σ τ advance
                  (g.horizonSurvival σ τ advance n) h x +
                δ * (n : ℝ) * g.nextExpectation σ τ advance
                  (g.horizonSurvival σ τ advance n) h x := by
                    push_cast
                    ring
            _ ≤ δ + g.nextExpectation σ τ advance
                (g.horizonCost σ τ advance n) h x :=
                  add_le_add hlow hnext
            _ ≤ g.expectedStageCost σ τ h x +
                g.nextExpectation σ τ advance
                  (g.horizonCost σ τ advance n) h x :=
                    add_le_add_left hstage _

private theorem real_le_of_cost_survival_bounds
    (u K M δ : ℝ) (c s : ℕ → ℝ)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (hupper : ∀ n, u ≤ c n + M * s n)
    (hweight : ∀ (n : ℕ), δ * (n : ℝ) * s n ≤ c n)
    (hbounded : ∀ n, c n ≤ K) : u ≤ K := by
  by_contra h
  have hε : 0 < u - K := by linarith
  have hp : 0 < δ * (u - K) := mul_pos hδ hε
  obtain ⟨n, hn⟩ := exists_nat_gt (M * K / (δ * (u - K)))
  have hbig : M * K < δ * (u - K) * (n : ℝ) := by
    have hquot := (div_lt_iff₀ hp).mp hn
    nlinarith
  have h1 : u - K ≤ M * s n := by
    have h₁ := hupper n
    have h₂ := hbounded n
    linarith
  have h2 : δ * (n : ℝ) * s n ≤ K :=
    (hweight n).trans (hbounded n)
  have hnnonneg : 0 ≤ δ * (n : ℝ) :=
    mul_nonneg (le_of_lt hδ) (Nat.cast_nonneg n)
  have hA := mul_le_mul_of_nonneg_right h1 hnnonneg
  have hB := mul_le_mul_of_nonneg_left h2 hM
  nlinarith [hA, hB]

theorem StochasticGame.horizonSurvival_antitone (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) :
    ∀ n h y,
      g.horizonSurvival σ τ advance (n + 1) h y ≤
        g.horizonSurvival σ τ advance n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonSurvival]
      | some x =>
          change g.nextExpectation σ τ advance
            (g.horizonSurvival σ τ advance 0) h x ≤ 1
          exact g.horizonSurvival_le_one σ τ advance 1 h (some x)
  | succ n ih =>
      intro h y
      cases y with
      | none => simp [StochasticGame.horizonSurvival]
      | some x =>
          change g.nextExpectation σ τ advance
              (g.horizonSurvival σ τ advance (n + 1)) h x ≤
            g.nextExpectation σ τ advance
              (g.horizonSurvival σ τ advance n) h x
          exact g.nextExpectation_mono σ τ advance _ _ ih h x

theorem StochasticGame.horizonPotential_nonneg (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (U : Option X → ℝ)
    (hU : ∀ y, 0 ≤ U y) :
    ∀ n h y, 0 ≤ g.horizonPotential σ τ advance U n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      exact hU y
  | succ n ih =>
      intro h y
      cases y with
      | none =>
          change 0 ≤ U none
          exact hU none
      | some x =>
          change 0 ≤ g.nextExpectation σ τ advance
            (g.horizonPotential σ τ advance U n) h x
          exact g.nextExpectation_nonneg σ τ advance _ ih h x

theorem StochasticGame.horizonPotential_le_survival_mul (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (U : Option X → ℝ)
    (hterminal : U none = 0) (M : ℝ)
    (hbound : ∀ x, U (some x) ≤ M) :
    ∀ n h y,
      g.horizonPotential σ τ advance U n h y ≤
        M * g.horizonSurvival σ τ advance n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      cases y with
      | none =>
          change U none ≤ M * 0
          simp [hterminal]
      | some x =>
          change U (some x) ≤ M * 1
          simpa using hbound x
  | succ n ih =>
      intro h y
      cases y with
      | none =>
          change U none ≤ M * 0
          simp [hterminal]
      | some x =>
          change g.nextExpectation σ τ advance
              (g.horizonPotential σ τ advance U n) h x ≤
            M * g.nextExpectation σ τ advance
              (g.horizonSurvival σ τ advance n) h x
          rw [← g.nextExpectation_const_mul]
          exact g.nextExpectation_mono σ τ advance _ _ ih h x

theorem StochasticGame.exists_uniform_label_bound (g : StochasticGame X)
    (U : Option X → ℝ) (hU : ∀ y, 0 ≤ U y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y, U y ≤ M := by
  classical
  let M : ℝ := ∑ y, U y
  have hM : 0 ≤ M := by
    dsimp [M]
    exact Finset.sum_nonneg (fun y _ => hU y)
  refine ⟨M, hM, ?_⟩
  intro y
  have hsplit : (∑ z ∈ Finset.univ.erase y, U z) + U y = M := by
    exact Finset.sum_erase_add Finset.univ U (Finset.mem_univ y)
  have hrest : 0 ≤ ∑ z ∈ Finset.univ.erase y, U z :=
    Finset.sum_nonneg (fun z _ => hU z)
  linarith

theorem StochasticGame.expectedShifted_eq_stage_add_nextLabel
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H)
    (U : Option X → ℝ) (h : H) (x : X) :
    expected (g.shiftedPayoff x U (U (some x))) (σ h x) (τ h x) =
      g.expectedStageCost σ τ h x +
        g.nextExpectation σ τ advance (fun _ y => U y) h x -
          U (some x) := by
  let M : g.MinAction x → g.MaxAction x → ℝ :=
    fun a b => g.cost x a b +
      ∑ y, g.transition x a b y * U y
  have hshift : g.shiftedPayoff x U (U (some x)) =
      fun a b => M a b + -(U (some x)) := by
    funext a b
    dsimp [M]
    rw [g.shiftedPayoff_eq_fullLabelResidual x a b U]
    ring
  rw [hshift, expected_add_const]
  have hM : expected M (σ h x) (τ h x) =
      g.expectedStageCost σ τ h x +
        g.nextExpectation σ τ advance (fun _ y => U y) h x := by
    rw [expected_rows]
    unfold StochasticGame.expectedStageCost StochasticGame.nextExpectation
    dsimp [M]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hM]
  ring

abbrev BellmanFamily (g : StochasticGame X) (U : Option X → ℝ) :=
  (x : X) → ValueCertificate (g.shiftedPayoff x U (U (some x)))

noncomputable def BellmanFamily.minPolicy {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U) :
    MinHistoryPolicy g H := fun _ x => (C x).minMix

noncomputable def BellmanFamily.maxPolicy {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U) :
    MaxHistoryPolicy g H := fun _ x => (C x).maxMix

theorem BellmanFamily.min_one_step {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U)
    (hzero : ∀ x, (C x).value = 0)
    (τ : MaxHistoryPolicy g H) (advance : HistoryUpdate g H)
    (h : H) (x : X) :
    g.expectedStageCost C.minPolicy τ h x +
      g.nextExpectation C.minPolicy τ advance (fun _ y => U y) h x ≤
        U (some x) := by
  have hb := (C x).upper (g.shiftedPayoff x U (U (some x))) (τ h x)
  change expected (g.shiftedPayoff x U (U (some x)))
    (C x).minMix (τ h x) ≤ (C x).value at hb
  rw [hzero x] at hb
  change expected (g.shiftedPayoff x U (U (some x)))
    (C.minPolicy h x) (τ h x) ≤ 0 at hb
  rw [g.expectedShifted_eq_stage_add_nextLabel
    C.minPolicy τ advance U h x] at hb
  linarith

theorem BellmanFamily.max_one_step {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U)
    (hzero : ∀ x, (C x).value = 0)
    (σ : MinHistoryPolicy g H) (advance : HistoryUpdate g H)
    (h : H) (x : X) :
    U (some x) ≤ g.expectedStageCost σ C.maxPolicy h x +
      g.nextExpectation σ C.maxPolicy advance (fun _ y => U y) h x := by
  have hb := (C x).lower (g.shiftedPayoff x U (U (some x))) (σ h x)
  change (C x).value ≤ expected (g.shiftedPayoff x U (U (some x)))
    (σ h x) (C x).maxMix at hb
  rw [hzero x] at hb
  change 0 ≤ expected (g.shiftedPayoff x U (U (some x)))
    (σ h x) (C.maxPolicy h x) at hb
  rw [g.expectedShifted_eq_stage_add_nextLabel
    σ C.maxPolicy advance U h x] at hb
  linarith

theorem BellmanFamily.min_finite_horizon {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U)
    (hzero : ∀ x, (C x).value = 0)
    (τ : MaxHistoryPolicy g H) (advance : HistoryUpdate g H) :
    ∀ n h y,
      g.horizonCost C.minPolicy τ advance n h y +
        g.horizonPotential C.minPolicy τ advance U n h y ≤ U y := by
  intro n
  induction n with
  | zero =>
      intro h y
      simp [StochasticGame.horizonCost, StochasticGame.horizonPotential]
  | succ n ih =>
      intro h y
      cases y with
      | none =>
          simp [StochasticGame.horizonCost, StochasticGame.horizonPotential]
      | some x =>
          change g.expectedStageCost C.minPolicy τ h x +
              g.nextExpectation C.minPolicy τ advance
                (g.horizonCost C.minPolicy τ advance n) h x +
              g.nextExpectation C.minPolicy τ advance
                (g.horizonPotential C.minPolicy τ advance U n) h x ≤
            U (some x)
          calc
            _ = g.expectedStageCost C.minPolicy τ h x +
                g.nextExpectation C.minPolicy τ advance
                  (fun h y => g.horizonCost C.minPolicy τ advance n h y +
                    g.horizonPotential C.minPolicy τ advance U n h y) h x := by
                  rw [g.nextExpectation_add]
                  ring
            _ ≤ g.expectedStageCost C.minPolicy τ h x +
                g.nextExpectation C.minPolicy τ advance (fun _ y => U y) h x :=
                  add_le_add_right
                    (g.nextExpectation_mono C.minPolicy τ advance _ _ ih h x) _
            _ ≤ U (some x) := C.min_one_step hzero τ advance h x

theorem BellmanFamily.max_finite_horizon {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U)
    (hzero : ∀ x, (C x).value = 0)
    (σ : MinHistoryPolicy g H) (advance : HistoryUpdate g H) :
    ∀ n h y,
      U y ≤ g.horizonCost σ C.maxPolicy advance n h y +
        g.horizonPotential σ C.maxPolicy advance U n h y := by
  intro n
  induction n with
  | zero =>
      intro h y
      simp [StochasticGame.horizonCost, StochasticGame.horizonPotential]
  | succ n ih =>
      intro h y
      cases y with
      | none =>
          simp [StochasticGame.horizonCost, StochasticGame.horizonPotential]
      | some x =>
          change U (some x) ≤
            g.expectedStageCost σ C.maxPolicy h x +
              g.nextExpectation σ C.maxPolicy advance
                (g.horizonCost σ C.maxPolicy advance n) h x +
              g.nextExpectation σ C.maxPolicy advance
                (g.horizonPotential σ C.maxPolicy advance U n) h x
          calc
            _ ≤ g.expectedStageCost σ C.maxPolicy h x +
                g.nextExpectation σ C.maxPolicy advance (fun _ y => U y) h x :=
                  C.max_one_step hzero σ advance h x
            _ ≤ g.expectedStageCost σ C.maxPolicy h x +
                g.nextExpectation σ C.maxPolicy advance
                  (fun h y => g.horizonCost σ C.maxPolicy advance n h y +
                    g.horizonPotential σ C.maxPolicy advance U n h y) h x :=
                  add_le_add_right
                    (g.nextExpectation_mono σ C.maxPolicy advance _ _ ih h x) _
            _ = _ := by rw [g.nextExpectation_add]; ring

theorem BellmanFamily.max_label_le_of_bounded_cost
    {g : StochasticGame X} {U : Option X → ℝ}
    (C : BellmanFamily g U) (hzero : ∀ x, (C x).value = 0)
    (hterminal : U none = 0) (hU : ∀ y, 0 ≤ U y)
    (σ : MinHistoryPolicy g H) (advance : HistoryUpdate g H)
    (h : H) (y : Option X) (K : ℝ)
    (hbounded : ∀ n, g.horizonCost σ C.maxPolicy advance n h y ≤ K) :
    U y ≤ K := by
  obtain ⟨δ, hδpos, hδ⟩ := g.exists_uniform_positive_cost
  obtain ⟨M, hM, hMbound⟩ := g.exists_uniform_label_bound U hU
  have hpot (n : ℕ) :
      g.horizonPotential σ C.maxPolicy advance U n h y ≤
        M * g.horizonSurvival σ C.maxPolicy advance n h y :=
    g.horizonPotential_le_survival_mul σ C.maxPolicy advance U
      hterminal M (fun x => hMbound (some x)) n h y
  have hupper (n : ℕ) :
      U y ≤ g.horizonCost σ C.maxPolicy advance n h y +
        M * g.horizonSurvival σ C.maxPolicy advance n h y := by
    have hfin := C.max_finite_horizon hzero σ advance n h y
    linarith [hpot n]
  exact real_le_of_cost_survival_bounds (U y) K M δ
    (fun n => g.horizonCost σ C.maxPolicy advance n h y)
    (fun n => g.horizonSurvival σ C.maxPolicy advance n h y)
    hδpos hM hupper
    (fun n => g.survival_weight_le_horizonCost σ C.maxPolicy
      advance δ hδpos hδ n h y)
    hbounded

theorem BellmanFamily.min_horizonCost_le {g : StochasticGame X}
    {U : Option X → ℝ} (C : BellmanFamily g U)
    (hzero : ∀ x, (C x).value = 0)
    (hU : ∀ y, 0 ≤ U y)
    (τ : MaxHistoryPolicy g H) (advance : HistoryUpdate g H)
    (n : ℕ) (h : H) (y : Option X) :
    g.horizonCost C.minPolicy τ advance n h y ≤ U y := by
  have hfin := C.min_finite_horizon hzero τ advance n h y
  have hpot := g.horizonPotential_nonneg C.minPolicy τ advance U hU n h y
  linarith

theorem LabelSettingCriterion.exists_bellman_family
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ U : Option X → ℝ,
      U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        ∃ cert : BellmanFamily g U, ∀ x, (cert x).value = 0 := by
  classical
  obtain ⟨U, hterminal, hnonneg, hcert⟩ := C.exists_global_bellman_labels
  let cert : BellmanFamily g U := fun x => Classical.choose (hcert x)
  exact ⟨U, hterminal, hnonneg, cert,
    fun x => Classical.choose_spec (hcert x)⟩

theorem LabelSettingCriterion.exists_min_finite_horizon_bound
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (U : Option X → ℝ) (σ : MinHistoryPolicy g H),
      U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        ∀ (τ : MaxHistoryPolicy g H) (n : ℕ) (h : H) (y : Option X),
          g.horizonCost σ τ advance n h y ≤ U y := by
  obtain ⟨U, hterminal, hnonneg, cert, hzero⟩ := C.exists_bellman_family
  exact ⟨U, cert.minPolicy, hterminal, hnonneg,
    fun τ n h y => cert.min_horizonCost_le hzero hnonneg τ advance n h y⟩

/-- Expected total nonnegative cost, allowing infinity. Monotone convergence
identifies it with the expectation of the pathwise sum of stage costs. -/
noncomputable def StochasticGame.totalCost (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h : H) (y : Option X) : ENNReal :=
  ⨆ n : ℕ, ENNReal.ofReal (g.horizonCost σ τ advance n h y)

theorem BellmanFamily.min_totalCost_le
    {g : StochasticGame X} {U : Option X → ℝ}
    (C : BellmanFamily g U) (hzero : ∀ x, (C x).value = 0)
    (hU : ∀ y, 0 ≤ U y)
    (τ : MaxHistoryPolicy g H) (advance : HistoryUpdate g H)
    (h : H) (y : Option X) :
    g.totalCost C.minPolicy τ advance h y ≤ ENNReal.ofReal (U y) := by
  unfold StochasticGame.totalCost
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal
    (C.min_horizonCost_le hzero hU τ advance n h y)

theorem BellmanFamily.max_totalCost_ge
    {g : StochasticGame X} {U : Option X → ℝ}
    (C : BellmanFamily g U) (hzero : ∀ x, (C x).value = 0)
    (hterminal : U none = 0) (hU : ∀ y, 0 ≤ U y)
    (σ : MinHistoryPolicy g H) (advance : HistoryUpdate g H)
    (h : H) (y : Option X) :
    ENNReal.ofReal (U y) ≤ g.totalCost σ C.maxPolicy advance h y := by
  let T := g.totalCost σ C.maxPolicy advance h y
  change ENNReal.ofReal (U y) ≤ T
  by_cases htop : T = ⊤
  · simp [htop]
  · have hbounded (n : ℕ) :
        g.horizonCost σ C.maxPolicy advance n h y ≤ T.toReal := by
      have hle : ENNReal.ofReal
          (g.horizonCost σ C.maxPolicy advance n h y) ≤ T := by
        dsimp [T, StochasticGame.totalCost]
        exact le_iSup (fun n : ℕ =>
          ENNReal.ofReal (g.horizonCost σ C.maxPolicy advance n h y)) n
      have hreal := ENNReal.toReal_mono htop hle
      rw [ENNReal.toReal_ofReal
        (g.horizonCost_nonneg σ C.maxPolicy advance n h y)] at hreal
      exact hreal
    have hlabel := C.max_label_le_of_bounded_cost hzero hterminal hU
      σ advance h y T.toReal hbounded
    calc
      ENNReal.ofReal (U y) ≤ ENNReal.ofReal T.toReal :=
        ENNReal.ofReal_le_ofReal hlabel
      _ = T := ENNReal.ofReal_toReal htop

theorem LabelSettingCriterion.exists_min_totalCost_bound
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (U : Option X → ℝ) (σ : MinHistoryPolicy g H),
      U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        ∀ (τ : MaxHistoryPolicy g H) (h : H) (y : Option X),
          g.totalCost σ τ advance h y ≤ ENNReal.ofReal (U y) := by
  obtain ⟨U, σ, hterminal, hnonneg, hbound⟩ :=
    C.exists_min_finite_horizon_bound advance
  refine ⟨U, σ, hterminal, hnonneg, ?_⟩
  intro τ h y
  unfold StochasticGame.totalCost
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (hbound τ n h y)

theorem LabelSettingCriterion.exists_stationary_saddle
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (U : Option X → ℝ)
      (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H),
      U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        (∀ (τ' : MaxHistoryPolicy g H) (h : H) (y : Option X),
          g.totalCost σ τ' advance h y ≤ ENNReal.ofReal (U y)) ∧
        (∀ (σ' : MinHistoryPolicy g H) (h : H) (y : Option X),
          ENNReal.ofReal (U y) ≤ g.totalCost σ' τ advance h y) := by
  obtain ⟨U, hterminal, hnonneg, cert, hzero⟩ := C.exists_bellman_family
  exact ⟨U, cert.minPolicy, cert.maxPolicy,
    hterminal, hnonneg,
    fun τ' h y => cert.min_totalCost_le hzero hnonneg τ' advance h y,
    fun σ' h y => cert.max_totalCost_ge hzero hterminal hnonneg
      σ' advance h y⟩

theorem LabelSettingCriterion.exists_bellman_bucket_gap
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ (η : ℝ) (U : Option X → ℝ) (cert : BellmanFamily g U),
      0 < η ∧ U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        (∀ x, (cert x).value = 0) ∧
        ∀ x (a : g.MinAction x) z
          (hz : z ∈ g.nonselfSupport x a),
          U (some x) - η < U z → (cert x).minMix.prob a = 0 := by
  obtain ⟨η, hη, hmargin⟩ := C.exists_bucket_threshold
  obtain ⟨U, hterminal, hnonneg, cert, hzero⟩ := C.exists_bellman_family
  refine ⟨η, U, cert, hη, hterminal, hnonneg, hzero, ?_⟩
  intro x a z hzSupport hz
  exact C.bucket_optimal_row_gap η hη hmargin U x (cert x)
    (hzero x) a z hzSupport hz

theorem LabelSettingCriterion.exists_bucket_causal_bellman_family
    {g : StochasticGame X} (C : LabelSettingCriterion g) :
    ∃ (η : ℝ) (U : Option X → ℝ) (cert : BellmanFamily g U),
      0 < η ∧ U none = 0 ∧ (∀ y, 0 ≤ U y) ∧
        (∀ x, (cert x).value = 0) ∧
        ∀ x, ∃ a : g.MinAction x,
          0 < (cert x).minMix.prob a ∧
            ∀ z ∈ g.nonselfSupport x a,
              U z ≤ U (some x) - η := by
  obtain ⟨η, U, cert, hη, hterminal, hnonneg, hzero, hgap⟩ :=
    C.exists_bellman_bucket_gap
  refine ⟨η, U, cert, hη, hterminal, hnonneg, hzero, ?_⟩
  intro x
  obtain ⟨a, ha⟩ := (cert x).minMix.exists_positive
  refine ⟨a, ha, ?_⟩
  intro z hzSupport
  by_contra hnot
  have hz : U (some x) - η < U z := lt_of_not_ge hnot
  have hzeroa := hgap x a z hzSupport hz
  linarith

theorem StochasticGame.tentativeRoot_eq_of_causal_certificate
    (g : StochasticGame X) (η : ℝ)
    (U Ucur : Option X → ℝ) (x : X)
    (settled : Finset (Option X))
    (cert : ValueCertificate
      (g.shiftedPayoff x U (U (some x))))
    (hzero : cert.value = 0)
    (hgap : ∀ (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → cert.minMix.prob a = 0)
    (hcovered : ∀ z, U z ≤ U (some x) - η → z ∈ settled)
    (hagree : ∀ z ∈ settled, Ucur z = U z)
    (hx : some x ∉ settled) :
    g.Usable settled x ∧
      g.tentativeRoot settled Ucur x = U (some x) := by
  classical
  let P : g.MinAction x → Prop :=
    fun a => g.nonselfSupport x a ⊆ settled
  have hzeroOutside : ∀ a, ¬P a → cert.minMix.prob a = 0 := by
    intro a ha
    obtain ⟨z, hzSupport, hzOutside⟩ := Finset.not_subset.mp ha
    have hzGap : U (some x) - η < U z := by
      by_contra hnot
      exact hzOutside (hcovered z (le_of_not_gt hnot))
    exact hgap a z hzSupport hzGap
  obtain ⟨a, haPos⟩ := cert.minMix.exists_positive
  have haEligible : P a := by
    by_contra hnot
    have hzeroa := hzeroOutside a hnot
    linarith
  have husable : g.Usable settled x := ⟨hx, ⟨a, haEligible⟩⟩
  let cRestricted := cert.restrict_rows
    (g.shiftedPayoff x U (U (some x))) P hzeroOutside
  have hmatrix :
      (fun row : {a : g.MinAction x // P a} =>
        g.shiftedPayoff x U (U (some x)) row.val) =
      (fun row : {a : g.MinAction x // P a} =>
        g.shiftedPayoff x Ucur (U (some x)) row.val) := by
    funext row b
    exact g.shiftedPayoff_eq_of_agree_on_support
      x row.val U Ucur (U (some x))
      (fun z hz => (hagree z (row.property hz)).symm) b
  have hcZero : cRestricted.value = 0 := by
    simpa [cRestricted, ValueCertificate.restrict_rows] using hzero
  let cRestrictedNew : ValueCertificate
      (fun row : {a : g.MinAction x // P a} =>
        g.shiftedPayoff x Ucur (U (some x)) row.val) :=
    Eq.mp (congrArg ValueCertificate hmatrix) cRestricted
  have hcZeroNew : cRestrictedNew.value = 0 := by
    exact (ValueCertificate.value_cast _ _ hmatrix cRestricted).trans hcZero
  obtain ⟨cTent, hTentZero⟩ :=
    g.tentativeRoot_certificate settled Ucur x husable
  have heq := g.restricted_root_unique x settled Ucur
    (U (some x)) (g.tentativeRoot settled Ucur x)
    cRestrictedNew cTent hcZeroNew hTentZero
  exact ⟨husable, heq.symm⟩

theorem StochasticGame.fullLabel_le_tentativeRoot
    (g : StochasticGame X)
    (U Ucur : Option X → ℝ) (x : X)
    (settled : Finset (Option X))
    (cert : ValueCertificate
      (g.shiftedPayoff x U (U (some x))))
    (hzero : cert.value = 0)
    (hagree : ∀ z ∈ settled, Ucur z = U z)
    (huse : g.Usable settled x) :
    U (some x) ≤ g.tentativeRoot settled Ucur x := by
  classical
  letI : Nonempty {a : g.MinAction x //
      g.nonselfSupport x a ⊆ settled} :=
    ⟨⟨Classical.choose huse.2, Classical.choose_spec huse.2⟩⟩
  letI : Nonempty (g.MaxAction x) := g.maxNonempty x
  let ctest : ValueCertificate
      (fun row : {a : g.MinAction x //
        g.nonselfSupport x a ⊆ settled} =>
        g.shiftedPayoff x Ucur (U (some x)) row.val) :=
    finiteGameCertificate _
  have htest : 0 ≤ ctest.value := by
    apply ctest.nonneg_of_max_test _ cert.maxMix
    intro row
    have hEq :
        (∑ b, cert.maxMix.prob b *
          g.shiftedPayoff x Ucur (U (some x)) row.val b) =
        ∑ b, cert.maxMix.prob b *
          g.shiftedPayoff x U (U (some x)) row.val b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [g.shiftedPayoff_eq_of_agree_on_support
        x row.val Ucur U (U (some x))
        (fun z hz => hagree z (row.property hz)) b]
    rw [hEq]
    have hb := cert.max_bound row.val
    rw [hzero] at hb
    exact hb
  obtain ⟨croot, hroot⟩ :=
    g.tentativeRoot_certificate settled Ucur x huse
  exact g.restricted_test_le_root_of_nonnegative_value
    x settled Ucur (U (some x))
    (g.tentativeRoot settled Ucur x)
    ctest croot htest hroot

noncomputable def StochasticGame.bucketPrefix (g : StochasticGame X)
    (U : Option X → ℝ) (L : ℝ) : Finset (Option X) := by
  classical
  exact Finset.univ.filter (fun y => y = none ∨ U y < L)

theorem StochasticGame.bucket_candidate_iff_true_bucket
    (g : StochasticGame X) (η L : ℝ) (U Ucur : Option X → ℝ)
    (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0)
    (hagree : ∀ y ∈ g.bucketPrefix U L, Ucur y = U y)
    (x : X) :
    (L ≤ U (some x) ∧ U (some x) < L + η) ↔
      g.Usable (g.bucketPrefix U L) x ∧
        g.tentativeRoot (g.bucketPrefix U L) Ucur x < L + η := by
  classical
  constructor
  · rintro ⟨hlow, hhigh⟩
    have hx : some x ∉ g.bucketPrefix U L := by
      simpa [StochasticGame.bucketPrefix] using
        (not_lt.mpr hlow)
    have hcovered : ∀ z, U z ≤ U (some x) - η →
        z ∈ g.bucketPrefix U L := by
      intro z hz
      have hzlt : U z < L := by linarith
      simp [StochasticGame.bucketPrefix, hzlt]
    obtain ⟨huse, hroot⟩ :=
      g.tentativeRoot_eq_of_causal_certificate η U Ucur x
        (g.bucketPrefix U L) (cert x) (hzero x)
        (hgap x) hcovered hagree hx
    exact ⟨huse, by rw [hroot]; exact hhigh⟩
  · rintro ⟨huse, htent⟩
    have hlow : L ≤ U (some x) := by
      by_contra hnot
      have hlt : U (some x) < L := lt_of_not_ge hnot
      exact huse.1 (by simp [StochasticGame.bucketPrefix, hlt])
    have hvalue := g.fullLabel_le_tentativeRoot U Ucur x
      (g.bucketPrefix U L) (cert x) (hzero x) hagree huse
    exact ⟨hlow, lt_of_le_of_lt hvalue htent⟩

noncomputable def StochasticGame.bucketCandidates (g : StochasticGame X)
    (settled : Finset (Option X)) (Ucur : Option X → ℝ)
    (L η : ℝ) : Finset X := by
  classical
  exact Finset.univ.filter (fun x =>
    g.Usable settled x ∧ g.tentativeRoot settled Ucur x < L + η)

theorem StochasticGame.bucketCandidates_eq_true_bucket
    (g : StochasticGame X) (η L : ℝ) (U Ucur : Option X → ℝ)
    (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0)
    (hagree : ∀ y ∈ g.bucketPrefix U L, Ucur y = U y) :
    g.bucketCandidates (g.bucketPrefix U L) Ucur L η =
      Finset.univ.filter (fun x =>
        L ≤ U (some x) ∧ U (some x) < L + η) := by
  classical
  ext x
  simp only [StochasticGame.bucketCandidates, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact (g.bucket_candidate_iff_true_bucket η L U Ucur cert
    hzero hgap hagree x).symm

theorem StochasticGame.bucket_candidate_root_exact
    (g : StochasticGame X) (η L : ℝ) (U Ucur : Option X → ℝ)
    (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0)
    (hagree : ∀ y ∈ g.bucketPrefix U L, Ucur y = U y)
    (x : X)
    (hx : x ∈ g.bucketCandidates (g.bucketPrefix U L) Ucur L η) :
    g.tentativeRoot (g.bucketPrefix U L) Ucur x = U (some x) := by
  classical
  have hcandidate : g.Usable (g.bucketPrefix U L) x ∧
      g.tentativeRoot (g.bucketPrefix U L) Ucur x < L + η := by
    simpa [StochasticGame.bucketCandidates] using hx
  have hband := (g.bucket_candidate_iff_true_bucket η L U Ucur cert
    hzero hgap hagree x).mpr hcandidate
  have hcovered : ∀ z, U z ≤ U (some x) - η →
      z ∈ g.bucketPrefix U L := by
    intro z hz
    have hzlt : U z < L := by linarith [hband.2]
    simp [StochasticGame.bucketPrefix, hzlt]
  exact (g.tentativeRoot_eq_of_causal_certificate η U Ucur x
    (g.bucketPrefix U L) (cert x) (hzero x) (hgap x)
    hcovered hagree hcandidate.1.1).2

noncomputable def StochasticGame.bucketUpdate (g : StochasticGame X)
    (settled : Finset (Option X)) (Ucur : Option X → ℝ)
    (L η : ℝ) : Option X → ℝ
  | none => Ucur none
  | some x =>
      if x ∈ g.bucketCandidates settled Ucur L η then
        g.tentativeRoot settled Ucur x
      else Ucur (some x)

theorem StochasticGame.bucket_step_settled_eq_prefix
    (g : StochasticGame X) (η L : ℝ) (hη : 0 < η)
    (U Ucur : Option X → ℝ) (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0)
    (hagree : ∀ y ∈ g.bucketPrefix U L, Ucur y = U y) :
    g.bucketPrefix U L ∪
      (g.bucketCandidates (g.bucketPrefix U L) Ucur L η).image some =
        g.bucketPrefix U (L + η) := by
  classical
  rw [g.bucketCandidates_eq_true_bucket η L U Ucur cert
    hzero hgap hagree]
  ext y
  cases y with
  | none => simp [StochasticGame.bucketPrefix]
  | some x =>
      simp only [Finset.mem_union, StochasticGame.bucketPrefix,
        Finset.mem_filter, Finset.mem_univ, true_and,
        Option.some_ne_none, false_or, Finset.mem_image]
      constructor
      · rintro (hlt | ⟨x', hx', hxx'⟩)
        · linarith
        · have hxeq : x' = x := by cases hxx'; rfl
          subst x'
          exact hx'.2
      · intro hlt
        by_cases hlow : U (some x) < L
        · exact Or.inl hlow
        · right
          exact ⟨x, ⟨le_of_not_gt hlow, hlt⟩, rfl⟩

theorem StochasticGame.bucket_step_labels_correct
    (g : StochasticGame X) (η L : ℝ) (hη : 0 < η)
    (U Ucur : Option X → ℝ) (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0)
    (hagree : ∀ y ∈ g.bucketPrefix U L, Ucur y = U y) :
    ∀ y ∈ g.bucketPrefix U (L + η),
      g.bucketUpdate (g.bucketPrefix U L) Ucur L η y = U y := by
  classical
  intro y hy
  have hstep := g.bucket_step_settled_eq_prefix η L hη U Ucur
    cert hzero hgap hagree
  rw [← hstep] at hy
  rcases Finset.mem_union.mp hy with hOld | hNew
  · cases y with
    | none =>
        change Ucur none = U none
        exact hagree none hOld
    | some x =>
        have hnot : x ∉ g.bucketCandidates
            (g.bucketPrefix U L) Ucur L η := by
          intro hcan
          have huse : g.Usable (g.bucketPrefix U L) x := by
            have hc : g.Usable (g.bucketPrefix U L) x ∧
                g.tentativeRoot (g.bucketPrefix U L) Ucur x < L + η := by
              simpa [StochasticGame.bucketCandidates] using hcan
            exact hc.1
          exact huse.1 hOld
        simp [StochasticGame.bucketUpdate, hnot]
        exact hagree (some x) hOld
  · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hNew
    subst y
    simp [StochasticGame.bucketUpdate, hx]
    exact g.bucket_candidate_root_exact η L U Ucur cert
      hzero hgap hagree x hx

structure BucketState (X : Type*) where
  settled : Finset (Option X)
  label : Option X → ℝ

noncomputable def StochasticGame.bucketRun (g : StochasticGame X)
    (η : ℝ) : ℕ → BucketState X
  | 0 => ⟨{none}, fun _ => 0⟩
  | n + 1 =>
      let t := g.bucketRun η n
      let L := (n : ℝ) * η
      ⟨t.settled ∪
          (g.bucketCandidates t.settled t.label L η).image some,
        g.bucketUpdate t.settled t.label L η⟩

theorem StochasticGame.bucketPrefix_zero (g : StochasticGame X)
    (U : Option X → ℝ) (hU : ∀ y, 0 ≤ U y) :
    g.bucketPrefix U 0 = {none} := by
  classical
  ext y
  cases y with
  | none => simp [StochasticGame.bucketPrefix]
  | some x =>
      simp [StochasticGame.bucketPrefix, not_lt.mpr (hU (some x))]

theorem StochasticGame.bucketRun_invariant
    (g : StochasticGame X) (η : ℝ) (hη : 0 < η)
    (U : Option X → ℝ) (hterminal : U none = 0)
    (hU : ∀ y, 0 ≤ U y)
    (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0) :
    ∀ n : ℕ,
      (g.bucketRun η n).settled =
        g.bucketPrefix U ((n : ℝ) * η) ∧
      ∀ y ∈ (g.bucketRun η n).settled,
        (g.bucketRun η n).label y = U y := by
  intro n
  induction n with
  | zero =>
      constructor
      · simpa [StochasticGame.bucketRun] using
          (g.bucketPrefix_zero U hU).symm
      · intro y hy
        have hyNone : y = none := by
          simpa [StochasticGame.bucketRun] using hy
        subst y
        simp [StochasticGame.bucketRun, hterminal]
  | succ n ih =>
      obtain ⟨hSet, hAgree⟩ := ih
      let L : ℝ := (n : ℝ) * η
      have hL : ((n + 1 : ℕ) : ℝ) * η = L + η := by
        dsimp [L]
        push_cast
        ring
      have hAgree' : ∀ y ∈ g.bucketPrefix U L,
          (g.bucketRun η n).label y = U y := by
        intro y hy
        apply hAgree
        rw [hSet]
        exact hy
      have hSetSucc : (g.bucketRun η (n + 1)).settled =
          g.bucketPrefix U (((n + 1 : ℕ) : ℝ) * η) := by
        change (g.bucketRun η n).settled ∪
          (g.bucketCandidates (g.bucketRun η n).settled
            (g.bucketRun η n).label L η).image some = _
        rw [hSet, hL]
        exact g.bucket_step_settled_eq_prefix η L hη U
          (g.bucketRun η n).label cert hzero hgap hAgree'
      refine ⟨hSetSucc, ?_⟩
      intro y hy
      have hyNext : y ∈ g.bucketPrefix U (L + η) := by
        rw [← hL, ← hSetSucc]
        exact hy
      change g.bucketUpdate (g.bucketRun η n).settled
        (g.bucketRun η n).label L η y = U y
      rw [hSet]
      exact g.bucket_step_labels_correct η L hη U
        (g.bucketRun η n).label cert hzero hgap hAgree' y hyNext

theorem StochasticGame.bucketRun_complete
    (g : StochasticGame X) (η : ℝ) (hη : 0 < η)
    (U : Option X → ℝ) (hterminal : U none = 0)
    (hU : ∀ y, 0 ≤ U y)
    (cert : BellmanFamily g U)
    (hzero : ∀ x, (cert x).value = 0)
    (hgap : ∀ x (a : g.MinAction x) z
      (hz : z ∈ g.nonselfSupport x a),
      U (some x) - η < U z → (cert x).minMix.prob a = 0) :
    ∃ n : ℕ,
      (g.bucketRun η n).settled = Finset.univ ∧
        ∀ y, (g.bucketRun η n).label y = U y := by
  obtain ⟨M, _, hM⟩ := g.exists_uniform_label_bound U hU
  obtain ⟨n, hn⟩ := exists_nat_gt (M / η)
  have hMlt : M < (n : ℝ) * η :=
    (div_lt_iff₀ hη).mp hn
  have hPrefix : g.bucketPrefix U ((n : ℝ) * η) =
      Finset.univ := by
    classical
    ext y
    simp only [StochasticGame.bucketPrefix,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _
      simp
    · intro _
      exact Or.inr ((hM y).trans_lt hMlt)
  obtain ⟨hSet, hAgree⟩ := g.bucketRun_invariant η hη U
    hterminal hU cert hzero hgap n
  have hComplete : (g.bucketRun η n).settled = Finset.univ := by
    rw [hSet, hPrefix]
  exact ⟨n, hComplete, fun y =>
    hAgree y (by rw [hComplete]; simp)⟩

theorem LabelSettingCriterion.bucket_run_stationary_saddle
    {g : StochasticGame X} (C : LabelSettingCriterion g)
    (advance : HistoryUpdate g H) :
    ∃ (η : ℝ) (n : ℕ)
      (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H),
      0 < η ∧
        (g.bucketRun η n).settled = Finset.univ ∧
        (g.bucketRun η n).label none = 0 ∧
        (∀ y, 0 ≤ (g.bucketRun η n).label y) ∧
        (∀ (τ' : MaxHistoryPolicy g H) (h : H) (y : Option X),
          g.totalCost σ τ' advance h y ≤
            ENNReal.ofReal ((g.bucketRun η n).label y)) ∧
        (∀ (σ' : MinHistoryPolicy g H) (h : H) (y : Option X),
          ENNReal.ofReal ((g.bucketRun η n).label y) ≤
            g.totalCost σ' τ advance h y) ∧
        (∀ (h₁ h₂ : H) (x : X), σ h₁ x = σ h₂ x) ∧
        (∀ (h₁ h₂ : H) (x : X), τ h₁ x = τ h₂ x) := by
  obtain ⟨η, U, cert, hη, hterminal, hnonneg, hzero, hgap⟩ :=
    C.exists_bellman_bucket_gap
  obtain ⟨n, hComplete, hlabels⟩ :=
    g.bucketRun_complete η hη U hterminal hnonneg cert hzero hgap
  refine ⟨η, n, cert.minPolicy, cert.maxPolicy,
    hη, hComplete, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlabels none]
    exact hterminal
  · intro y
    rw [hlabels y]
    exact hnonneg y
  · intro τ' h y
    rw [hlabels y]
    exact cert.min_totalCost_le hzero hnonneg τ' advance h y
  · intro σ' h y
    rw [hlabels y]
    exact cert.max_totalCost_ge hzero hterminal hnonneg σ' advance h y
  · intro h₁ h₂ x
    rfl
  · intro h₁ h₂ x
    rfl

end MixedLabelSetting

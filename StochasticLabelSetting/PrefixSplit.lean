import StochasticLabelSetting.FinitePathLaw
namespace MixedLabelSetting

noncomputable def prefixSplitEquiv (A : Type*) (n : ℕ) :
    ((i : Finset.Iic (n + 1)) → A) ≃
      (((i : Finset.Iic n) → A) × A) := by
  classical
  refine
    { toFun := fun w =>
        ((fun i => w ⟨i.val, Finset.mem_Iic.mpr
          (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩),
          w ⟨n + 1, by simp⟩)
      invFun := fun p i =>
        if hi : i.val ≤ n then p.1 ⟨i.val, Finset.mem_Iic.mpr hi⟩
        else p.2
      left_inv := ?_
      right_inv := ?_ }
  · intro w
    funext i
    dsimp
    split_ifs with hi
    · rfl
    · have heq : i = ⟨n + 1, by simp⟩ := by
        apply Subtype.ext
        have hle := Finset.mem_Iic.mp i.property
        change (i : ℕ) = n + 1
        omega
      simp [heq]
  · rintro ⟨v, s⟩
    apply Prod.ext
    · funext i
      dsimp
      simp [Finset.mem_Iic.mp i.property]
    · simp

theorem sum_prefix_split {A M : Type*} [Fintype A] [AddCommMonoid M]
    (n : ℕ) (F : ((i : Finset.Iic (n + 1)) → A) → M) :
    (∑ w, F w) =
      ∑ v : ((i : Finset.Iic n) → A),
        ∑ s : A, F ((prefixSplitEquiv A n).symm (v, s)) := by
  classical
  calc
    (∑ w, F w) =
        ∑ p : (((i : Finset.Iic n) → A) × A),
          F ((prefixSplitEquiv A n).symm p) := by
            exact Fintype.sum_equiv (prefixSplitEquiv A n) _ _
              (fun w => by simp)
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem StochasticGame.pathMeasure_prefix_sum_succ
    {X H : Type*} [Fintype X] [DecidableEq X]
    (g : StochasticGame X)
    (σ : MinHistoryPolicy g H) (τ : MaxHistoryPolicy g H)
    (advance : HistoryUpdate g H) (h₀ : H) (y₀ : Option X)
    (n : ℕ) (F : ((i : Finset.Iic (n + 1)) → GameStep g) → ENNReal) :
    (∑ w : ((i : Finset.Iic (n + 1)) → GameStep g),
      ((g.pathMeasure σ τ advance h₀ y₀).map
        (Preorder.frestrictLe (n + 1))) {w} * F w) =
      ∑ v : ((i : Finset.Iic n) → GameStep g),
        ∑ s : GameStep g,
          (ENNReal.ofReal (g.stepWeight σ τ
              (g.afterPrefix advance h₀ y₀ n v).1
              (g.afterPrefix advance h₀ y₀ n v).2 s) *
            ((g.pathMeasure σ τ advance h₀ y₀).map
              (Preorder.frestrictLe n)) {v}) *
              F ((prefixSplitEquiv (GameStep g) n).symm (v, s)) := by
  classical
  rw [sum_prefix_split]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro s _
  let w := (prefixSplitEquiv (GameStep g) n).symm (v, s)
  have hsplit : (prefixSplitEquiv (GameStep g) n) w = (v, s) :=
    Equiv.apply_symm_apply _ _
  have hv : (fun i : Finset.Iic n => w ⟨i.val,
      Finset.mem_Iic.mpr
        (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩) = v := by
    exact congrArg Prod.fst hsplit
  have hs : w ⟨n + 1, by simp⟩ = s := by
    exact congrArg Prod.snd hsplit
  change ((g.pathMeasure σ τ advance h₀ y₀).map
      (Preorder.frestrictLe (n + 1))) {w} * F w = _
  rw [g.pathMeasure_prefix_singleton_succ σ τ advance h₀ y₀ n w]
  simp only [hv, hs]
  rfl

theorem StochasticGame.afterPrefix_split_succ
    {X H : Type*} [Fintype X] [DecidableEq X]
    (g : StochasticGame X) (advance : HistoryUpdate g H)
    (h₀ : H) (y₀ : Option X) (n : ℕ)
    (v : (i : Finset.Iic n) → GameStep g) (s : GameStep g) :
    g.afterPrefix advance h₀ y₀ (n + 1)
        ((prefixSplitEquiv (GameStep g) n).symm (v, s)) =
      g.advanceStep advance (g.afterPrefix advance h₀ y₀ n v) s := by
  let w := (prefixSplitEquiv (GameStep g) n).symm (v, s)
  have hsplit : (prefixSplitEquiv (GameStep g) n) w = (v, s) :=
    Equiv.apply_symm_apply _ _
  have hv : (fun i : Finset.Iic n => w ⟨i.val,
      Finset.mem_Iic.mpr
        (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩) = v := by
    exact congrArg Prod.fst hsplit
  have hs : w ⟨n + 1, by simp⟩ = s := by
    exact congrArg Prod.snd hsplit
  change g.advanceStep advance
      (g.afterPrefix advance h₀ y₀ n
        (fun i => w ⟨i.val, Finset.mem_Iic.mpr
          (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩))
      (w ⟨n + 1, by simp⟩) = _
  rw [hv, hs]

noncomputable def StochasticGame.prefixCostReal
    {X : Type*} [Fintype X] [DecidableEq X]
    (g : StochasticGame X) (n : ℕ)
    (w : (i : Finset.Iic n) → GameStep g) : ℝ :=
  ∑ k : Fin (n + 1),
    g.stepCostReal (w ⟨k.val,
      Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩)

theorem StochasticGame.prefixCostReal_nonneg
    {X : Type*} [Fintype X] [DecidableEq X]
    (g : StochasticGame X) (n : ℕ)
    (w : (i : Finset.Iic n) → GameStep g) :
    0 ≤ g.prefixCostReal n w := by
  unfold StochasticGame.prefixCostReal
  apply Finset.sum_nonneg
  intro k _
  exact g.stepCostReal_nonneg _

theorem StochasticGame.prefixCostReal_split_succ
    {X : Type*} [Fintype X] [DecidableEq X]
    (g : StochasticGame X) (n : ℕ)
    (v : (i : Finset.Iic n) → GameStep g) (s : GameStep g) :
    g.prefixCostReal (n + 1)
        ((prefixSplitEquiv (GameStep g) n).symm (v, s)) =
      g.prefixCostReal n v + g.stepCostReal s := by
  let w := (prefixSplitEquiv (GameStep g) n).symm (v, s)
  have hsplit : (prefixSplitEquiv (GameStep g) n) w = (v, s) :=
    Equiv.apply_symm_apply _ _
  have hv : (fun i : Finset.Iic n => w ⟨i.val,
      Finset.mem_Iic.mpr
        (Nat.le_succ_of_le (Finset.mem_Iic.mp i.property))⟩) = v := by
    exact congrArg Prod.fst hsplit
  have hs : w ⟨n + 1, by simp⟩ = s := by
    exact congrArg Prod.snd hsplit
  unfold StochasticGame.prefixCostReal
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    have hk := congrFun hv ⟨k.val,
      Finset.mem_Iic.mpr (Nat.le_of_lt_succ k.isLt)⟩
    simpa using congrArg g.stepCostReal hk
  · simpa using congrArg g.stepCostReal hs

end MixedLabelSetting

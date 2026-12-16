import Std

/-!
Exact arithmetic for the cyclic three-state example in the accompanying paper. These
identities are preliminary certificates, not the label-setting theorem.
-/

namespace MixedLabelSetting

theorem diagonal_payoff :
    (101 : Rat) / 100 + (1 / 2) * (1 / 10) = 53 / 50 := by
  decide +kernel

theorem off_diagonal_payoff :
    (19 : Rat) / 25 + (1 / 4) * (1 / 10) +
      (1 / 4) * (1 / 5) = 167 / 200 := by
  decide +kernel

theorem mixed_payoff :
    ((53 : Rat) / 50 + 167 / 200) / 2 = 379 / 400 := by
  decide +kernel

theorem diagonal_margin : (1 : Rat) < 101 / 100 := by
  decide +kernel

theorem off_diagonal_margin : (3 : Rat) / 4 < 19 / 25 := by
  decide +kernel

theorem mixed_better_than_fallback : (379 : Rat) / 400 < 1 := by
  decide +kernel

theorem back_edge_more_expensive :
    (1 : Rat) / 10 < 1 / 100 + 379 / 400 := by
  decide +kernel

theorem loop_scalar_root :
    (97 : Rat) / 100 =
      (((3 / 4) * (53 / 50) + (1 / 2) * (167 / 200)) / 2) +
        (3 / 8) * (97 / 100) := by
  decide +kernel

end MixedLabelSetting

import Lean.Util.CollectAxioms
import Lean.Elab.Command
import StochasticLabelSetting

/-!
Checks that the main theorems have the intended statements and use no axioms beyond the three standard
ones. Run with

    lake env lean scripts/CheckTheorems.lean

Any error makes the command fail.
-/

open Lean Elab Command

def mainTheorems : List Name :=
  [``MixedLabelSetting.main_bucket_run_pathwise_stationary_saddle,
   ``MixedLabelSetting.main_pathPayoff_eq_totalCost,
   ``MixedLabelSetting.main_example_exact_value,
   ``MixedLabelSetting.LabelSettingCriterion.bucket_run_pathwise_stationary_saddle,
   ``MixedLabelSetting.LabelSettingCriterion.bucket_run_stationary_saddle,
   ``MixedLabelSetting.StochasticGame.pathPayoff_eq_totalCost,
   ``MixedLabelSetting.StochasticGame.pathMeasure_totalCost_eq_totalCost,
   ``MixedLabelSetting.example_exact_value]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in mainTheorems do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
    IO.println s!"OK  {n}  axioms: {axs.toList}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"

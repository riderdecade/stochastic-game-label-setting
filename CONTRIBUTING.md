# Contributing

## Useful tasks

1. Review the definitions in [`StochasticLabelSetting/`](StochasticLabelSetting/)
   (see the table in the README) and [docs/problem.md](docs/problem.md) against the
   source problem and the literature: simultaneous mixed play, strictly positive costs,
   the fallback and margin criterion.
2. Instantiate the three-state example of the paper as a `StochasticGame` together with
   a `LabelSettingCriterion`, so that the example is checked end to end.
3. Weaken the assumptions: nonnegative costs, or a criterion without a deterministic
   fallback to every successor.
4. Find a game outside the criterion for which label setting still works, or one for which
   it fails.
5. Report whether `scripts/verify.sh` works on your system.

## Rules

- No `sorry`, no new axioms, no `native_decide`.
- Run `scripts/verify.sh` before proposing a change.
- A change in the definitions (`StochasticGame`, `LabelSettingCriterion`, the policies,
  `pathMeasure`, `bucketRun`) or in `Results.lean` changes what is claimed. Propose it
  separately and explain why.
- Keep claims in the documentation to what lean checks. Mark written but
  unformalized arguments as such.

Contributions are accepted under the Apache License 2.0, as in [LICENSE](LICENSE).

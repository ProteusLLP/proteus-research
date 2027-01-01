# Formal verification of exact Gamma prediction intervals

This Lean 4 / Mathlib project formalises the finite-sample upper prediction
bound in [the paper](../paper/gamma_prediction_interval_final.tex)
for independent Gamma observations with unknown positive shape and scale.
It covers every observed sample size `n ≥ 2`, including the singular case
`n = 2`.

## Build

Install [Elan](https://github.com/leanprover/elan); the toolchain and
Mathlib revision are pinned in `lean-toolchain` and `lakefile.toml`.
From this directory run:

```sh
lake exe cache get
lake build
lake env lean GammaPredictionComplete.lean
```

The default Lake target is `GammaPredictionComplete`. The final file prints
the axiom dependencies of the following three theorems, all in namespace
`GammaPrediction.Denominator`:

- `gamma_exact_upper_all`: for every natural `n ≥ 2`, shape `α > 0`,
  scale `θ > 0` and probability `0 < p < 1`, the upper prediction bound
  computed from the past observations has exact coverage `p` in the iid
  Gamma experiment.
- `inversion_unique_all`: for every observed dispersion `d > 0`, sample
  size `n ≥ 2` and interior probability, there is a unique share in
  `(0,1)` solving the predictive equation.
- `predictionShare_unique_all`: the share used by the prediction bound is
  that interior solution.

The proof includes the almost-sure positivity of observed dispersion.
Only `propext`, `Classical.choice` and `Quot.sound` occur in the final
axiom audits. There are no admitted proofs or project-specific axioms.

## Structure and correspondence with the paper

| Paper result | Main Lean modules |
| --- | --- |
| Gamma experiment, augmentation, endpoint construction | `GammaPredictionEndpointProof`, `GammaSamplingBridge`, `GammaIIDSampling` |
| Reference law, conditional calibration, general shape | `GammaDensity`, `GammaCalibration`, `GammaShapeTilt`, `GammaNormalizedTilt` |
| Beta-product identity for three observations (via moments), law recursion | `GammaBaseBeta`, `GammaCompactMoment`, `GammaBaseMoments`, `GammaBaseEuler`, `GammaBaseIdentity`, `GammaProductIdentification` |
| Pointwise density monotonicity, continuity and divergence | `GammaDenominator`, `GammaRegularity`, `GammaPointwise`, `GammaInversionLimits` |
| Branch substitutions, monotone inversion, coverage for n ≥ 3 | `GammaBranchGeometry`, `GammaAnalyticInversion`, `GammaInversionContinuity`, `GammaInversionCoverage`, `GammaInversionTheorem` |
| Singular two-observation density, integrability, normalisation and inversion | `GammaTwoObservation`, `GammaTwoCalibration`, `GammaTwoIntegrability`, `GammaTwoScaled`, `GammaTwoNormalizer`, `GammaBranchContinuity`, `GammaTwoInversion` |
| All sample sizes | `GammaPredictionComplete` |

The construction uses pointwise density versions on positive support, not
arbitrary almost-everywhere-equal density representatives. It establishes
the exact statistical theorem using integral definitions and does not
certify the series or contour formulae, the asymptotic propositions, or
floating-point quadrature, root finding or interpolation in the Python code.

[Verification.txt](Verification.txt) records the successful module checks
and final axiom audits on 31 December 2026. The modules were checked against
the pinned cached Mathlib installation; a fresh independent build was not
run at that time. The repository workflow builds the same source from the
pinned toolchain and audits the final theorems on future changes.
[CompletionNotes.md](CompletionNotes.md) contains the historical proof notes
in chronological order; the final section supersedes earlier outstanding
obligations.

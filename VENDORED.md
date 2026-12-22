# Vendored code

Unmodified copies of parts of two companion formalizations by the same author (Apache-2.0). Do not edit them here.

| Folder | Source | Commit | Files | Used for |
|---|---|---|---|---|
| `HarmonicMeasureDensities/` | [MR2086705](https://github.com/joaquimortega/MR2086705), J. Ortega-Cerdà, K. Seip, *Harmonic measure and uniform densities* (2004) | `d2777218` (tag `v1.0`) | all except `RadialBubbles.lean`, `AnalyticGrowth.lean` | harmonic measure, the densities of Seip, Theorem 3.2 |
| `InterpolationConstant/` | [MR2036925](https://github.com/joaquimortega/MR2036925), A. Nicolau, J. Ortega-Cerdà, K. Seip, *The constant of interpolation* (2004) | `0dc5c769` | `Defs`, `HalfPlane`, `Blaschke`, `Constant`, `Jones`, `Majorant`, `Duality` | Carleson's interpolation theorem in the half-plane |

## Adapted proof

`DensitiesHarmonicMeasure/PaleyWienerConverse.lean` is adapted from [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (commit `b1f62893`, Apache-2.0): the modules `Analysis.Contour.HorizontalLineShift`,
`Analysis.Fourier.PaleyWiener.DecaySupport` and `Analysis.Fourier.PaleyWiener.Converse`. New here: `tendsto_integral_vertical` and `integral_horizontal_eq`, which replace the residue theorem for cycles by
Cauchy's theorem for a rectangle. The reason is that `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` is too expensive for the kernel check of `lake comparator`.

## Root files

The two root files `HarmonicMeasureDensities.lean` and `InterpolationConstant.lean` are new: they only import the last module of each folder.

# Vendored code

Unmodified copies of parts of two companion formalizations by the same author (Apache-2.0). Do not edit them here.

| Folder | Source | Commit | Files | Used for |
|---|---|---|---|---|
| `HarmonicMeasureDensities/` | [MR2086705](https://github.com/joaquimortega/MR2086705), J. Ortega-Cerdà, K. Seip, *Harmonic measure and uniform densities* (2004) | `d2777218` (tag `v1.0`) | all except `RadialBubbles.lean`, `AnalyticGrowth.lean` | harmonic measure, the densities of Seip, Theorem 3.2 |
| `InterpolationConstant/` | [MR2036925](https://github.com/joaquimortega/MR2036925), A. Nicolau, J. Ortega-Cerdà, K. Seip, *The constant of interpolation* (2004) | `0dc5c769` | `Defs`, `HalfPlane`, `Blaschke`, `Constant`, `Jones`, `Majorant`, `Duality` | Carleson's interpolation theorem in the half-plane |

The two root files `HarmonicMeasureDensities.lean` and `InterpolationConstant.lean` are new: they only import the last module of each folder.

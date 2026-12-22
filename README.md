# Formalization of Ortega-Cerdà, *Densities and harmonic measure* (2006)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, *Densities and harmonic measure*, Potential Theory in Matsue, Adv. Stud. Pure Math. **44** (2006), 67–76. MR2277823.

Page numbers are those of the volume. The formalization was directed by the author.

The paper is a **survey**: it defines several densities of sequences and quotes, without proof, one theorem for each. This repository has the definitions, proofs of a good part of the
quoted theorems, and a precise list of what is not proved. **No quoted result is assumed**: no statement has a hypothesis that stands for a theorem of the literature.

## What is proved

| Paper | Status | Lean (namespace `DHM`) |
|---|---|---|
| Uniqueness sets of `PW_τ` (p. 68): a finite number of points can be moved; sets with a finite accumulation point; finite sets | proved | `isUniquenessPW_union_iff`, `isUniquenessPW_of_accPt`, `not_isUniquenessPW_of_finite` |
| `D_BM(Λ) ≥ D̄(Λ)` (p. 69) | proved | `classicalDensity_le_bmDensity` |
| **Theorem 2.1** (Beurling–Malliavin) | **not proved**; only two weaker statements: `liminf n_Λ(r)/2r > τ` implies uniqueness, and `D⁺_BN(Λ) < τ` implies non-uniqueness | `isUniquenessPW_of_lt_liminf`, `not_isUniquenessPW_of_bnUpperDensity_lt` |
| The limits in `D^±_BN` exist (p. 69) | proved | `tendsto_lowerCount`, `tendsto_upperCount` |
| **Theorem 2.2** (Beurling), sampling in `PW_τ` | proved | `theorem2_2` |
| **Theorem 2.3** (Beurling), interpolation in `PW_τ` | proved | `theorem2_3` |
| **Theorem 2.4** (Seip) | **in part**: interpolating for `B_τ` implies `D⁺_S(Λ) ≤ τ`, and `D⁺_h(Λ) ≤ τ`. The strict inequality, the sufficiency and the half on sampling are not proved | `upperDensity_le_of_isInterpolatingBergman`, `upperHarmonicDensity_le_of_isInterpolatingBergman` |
| **Theorem 2.5** (Korenblum, Seip) | **first half**, with the sharp constant: `D_K(Λ) > τ` implies that `Λ` is a uniqueness set for `B_τ`. The converse, a construction of functions with given zeros, is not proved | `theorem2_5_uniqueness`, `korenblumDensity_le_of_memBergman` |
| **Theorem 2.6** (Marco, Massaneda, Ortega-Cerdà) | not repeated here; it is proved in the formalization of that paper (MR2006561) | `MMO.theoremA_top`, `MMO.theoremB` there |
| **Theorem 3.1** (Garnett, Gehring, Jones) | proved | `theorem3_1` |
| **Theorem 3.2** (Ortega-Cerdà, Seip), and the positivity of the densities | proved | `theorem3_2`, `harmonicDensity_pos` |

All definitions used in these statements are in [`DensitiesHarmonicMeasure/Defs.lean`](DensitiesHarmonicMeasure/Defs.lean) and in
[`HarmonicMeasureDensities/Defs.lean`](HarmonicMeasureDensities/Defs.lean), which import only Mathlib.

**Also not formalized**: formula (2.2) with the Green function of the flower, the remarks on the Poisson equation, the weighted densities of Section 2.5, and the remarks on Riemann surfaces.

**Vendored code** ([`VENDORED.md`](VENDORED.md)). `HarmonicMeasureDensities/` comes from the formalization of Ortega-Cerdà–Seip, *Harmonic measure and uniform densities* (MR2086705); Theorem 3.2 is its main
theorem. `InterpolationConstant/` comes from the formalization of Nicolau–Ortega-Cerdà–Seip, *The constant of interpolation* (MR2036925), and is used for Carleson's theorem in Theorem 3.1. `DensitiesHarmonicMeasure/PaleyWienerConverse.lean` is adapted from Tau Ceti.

## What the formalization found

[`NOTEBOOK.md`](NOTEBOOK.md) has 32 entries; the main ones:

- **The constants of Theorems 2.1–2.3** (N-01) do not fit the printed definition of `PW_τ`: one half of each theorem is false as printed (`theorem2_1_printed_false`, `theorem2_2_printed_false`,
  `theorem2_3_printed_false`). With `|f(z)| ≤ C e^{πτ|Im z|}` the critical density is `τ` in the three theorems. This is the normalisation used here.
- **The Beurling–Malliavin density** (N-03): the denominator `a_k²` must be `(1 + a_k)²`; otherwise one point near `0` changes the density and Theorem 2.1 fails (`bmDensityPosPrinted_counterexample`).
- **The Beurling–Carleson entropy** (N-05) is misprinted: with the printed formula `D_K(Λ) = ∞` for every `Λ` (`densityOfEntropy_entropyPrinted`).
- **The sketch of the proof of Korenblum's condition** (N-06, N-20): the lower bound of the Green function of the flower `F(E)` is false near its boundary, and `0` may not be an interior point.
  A larger region, tangent to the circle at `E`, repairs both, and it gives the sharp constant with only the maximum principle and explicit Poisson integrals (N-07, `blueprint/M11_Korenblum.md`).

A corrected version of the paper is [`fixed/densities_harmonic_measure_fixed.pdf`](fixed/densities_harmonic_measure_fixed.pdf).

## Status

**No `sorry`.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The 22 theorems of [`comparator/statements.lean`](comparator/statements.lean) are accepted by
[comparator](https://github.com/leanprover/comparator) against the self-contained file [`DHMChallenge.lean`](DHMChallenge.lean) (see [`comparator/README.md`](comparator/README.md)).
The library (about 7,700 lines, 17 files, without the vendored code) builds without warnings with the Mathlib standard linter set, and `#lint` reports no error; see
[`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Paley–Wiener functions, Jensen's formula, Montel's theorem, Harnack's inequality, Perron's method).

```sh
lake exe cache get
lake build DensitiesHarmonicMeasure   # the Tau Ceti modules used are compiled on the first build
```

## Repository

| Path | Content |
|---|---|
| `DensitiesHarmonicMeasure/` | the formalization, one file per module (`blueprint/README.md`, §3) |
| `HarmonicMeasureDensities/`, `InterpolationConstant/` | vendored files of two companion formalizations (`VENDORED.md`) |
| `DHMChallenge.lean`, `DHMSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design, one detailed proof document per module, quality pass |
| `reviews/` | independent reviews: paper audit (rv0), scaffold (rv1, rv2) |
| `NOTEBOOK.md` | errors, gaps, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (59 changes; the TeX and the red-marked version are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by Claude Opus 5.6, implementation by Claude Sonnet 5.6. License: Apache-2.0.

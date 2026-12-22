# Blueprint — MR2277823, *Densities and harmonic measure*

## 1. What the paper is and what is formalized
A survey. It defines several densities and quotes one theorem for each. Its own mathematical content is the definitions, some remarks, and a sketch of the proof of the necessary condition of Korenblum. The formalization has:

| Paper | Status | Module |
|---|---|---|
| §2.1 remarks on uniqueness sets (p. 68): moving zeros, finite sets, accumulation points | proved | M01 |
| §2.1 the density `D_BM`; `D_BM ≥ D̄`; lattices, finite sets | proved, with a corrected definition | M04 |
| Theorem 2.1 (Beurling–Malliavin) | **not formalized**; weak form by Jensen's formula (`liminf n_Λ(r)/2r > τ` ⟹ uniqueness), and `D⁺_BN < τ` ⟹ not uniqueness | M07, M06 |
| Theorem 2.2 (Beurling, sampling) | proved | M08 |
| Theorem 2.3 (Beurling, interpolation) | proved | M06 |
| Theorem 2.4 (Seip) | only: interpolating ⟹ `D⁺_S ≤ τ`; the half on sampling is not even stated | M09 |
| Theorem 2.5 (Korenblum, Seip) | first half proved, with the sharp constant: `D_K(Λ) > τ` ⟹ uniqueness | M10, M11 |
| Theorem 2.6 (Marco, Massaneda, Ortega-Cerdà) | not repeated here: proved in the formalization of MR2006561 (`MMO.theoremA_top`, `MMO.theoremB`) | – |
| Theorem 3.1 (Garnett, Gehring, Jones) | proved | M12 |
| Theorem 3.2 (Ortega-Cerdà, Seip) | proved (companion formalization MR2086705, vendored) | M13 |
| The constants printed in Theorems 2.1–2.3, the printed `‖S_A‖`, the printed entropy | shown to be wrong | M13, M04, M10 |

No result is assumed: there are no hypotheses standing for quoted theorems.

## 2. Conventions
`Defs.lean` (only Mathlib and `HMD.Defs`): sequences are sets, densities are in `[0,∞]`, `PW_τ` is normalised by `e^{πτ|Im z|}` (NOTEBOOK N-01), so that the critical density is `τ`. Disk notation (`𝔻`, `rho`, `pdisk`, `green`, `mob`, harmonic measure) is that of `HMD`.

## 3. Modules
| | File | Content | Depends on |
|---|---|---|---|
| – | `Separated` | separated sets of real numbers | Defs |
| – | `Holomorphic` | mean value bound of `|f|²`, Jensen's formula as an inequality | Tau Ceti |
| M01 | `PaleyWienerConverse` | the Paley–Wiener theorem, adapted from Tau Ceti (`VENDORED.md`) | Tau Ceti |
| M01 | `PaleyWiener` | densities in `L²(-πτ,πτ)`, lattice basis, Phragmén–Lindelöf, `∑|f(a)|² ≤ C∫|f|²`, uniqueness sets | PaleyWienerConverse, Separated, Holomorphic, Tau Ceti |
| M02 | `HilbertLemmas` | weak compactness; two comparison inequalities | – |
| M03 | `NyquistDensity` | limits, lattices, comparison with a lattice | Separated |
| M04 | `BeurlingMalliavin` | elementary properties of `D_BM` | M01, M03 |
| M05 | `Lagrange` | Lagrange functions of perturbed lattices | – |
| M06 | `Interpolation` | Theorem 2.3 | M01, M02, M03, M05 |
| M07 | `Bernstein` | Jensen's formula, Beurling's inequality `sup_ℝ|f| ≤ K sup_Λ|f|` | M01, M03 |
| M08 | `Sampling` | Theorem 2.2 | M01, M02, M03, M07 |
| M09 | `Bergman` | part of Theorem 2.4 | Holomorphic, HMD |
| M10 | `Entropy` | `κ̂(E)` and the mean of `log 1/d(·,E)` | Defs |
| M11 | `Korenblum` | first half of Theorem 2.5 | M09 (mean value bound), M10, HMD |
| M12 | `GarnettGehringJones` | Theorem 3.1 | HMD, CI |
| M13 | `Main` | Theorem 3.2, wrong constants | M01, M03, M04, M06, HMD |

Vendored (`VENDORED.md`): `HarmonicMeasureDensities` (`HMD`), `InterpolationConstant` (`CI`).

## 4. Routes
* **2.3, sufficiency**: explicit Lagrange functions `∏(1 - z/γ_k)` compared with `sin πz/πz` factor by factor, with a polynomially bounded quotient that a factor `sinc(εz/n)^n` absorbs. **2.2, sufficiency**: compactness and Jensen for functions bounded on `ℝ`, then multiplication by `sinc(ε(· - x))` and integration in `x`.
* **2.2 and 2.3, necessity**: comparison of `#(Λ∩I)` with the dimension of the span of the lattice functions (Ramanathan–Steger), which replaces Landau's operators.
* **2.5**: maximum principle for `log|f| + ∑log 1/|φ_a| - P[h]` in the region `1 - |z| > c(d(z,E)+η)^{1+ε}`, with explicit Poisson integrals `P[h]`.
* **3.1**: `M ≤ (1-ε)(log 1/c' + H(c')M)` for the largest Green sum `M`, with Harnack's constant `H(c') → 1`.

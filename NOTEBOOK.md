# NOTEBOOK — MR2277823, Densities and harmonic measure

Mistakes, gaps, clarifications and possible simplifications found in the source while formalizing it. Pages are those of the journal.
Types: **E** error, **G** gap, **T** typo, **C** clarification, **S** simplification.

| Id | Page | Type | Entry |
|---|---|---|---|
| N-01 | 68–70 | E | The constants of Theorems 2.1–2.3 do not agree with the definition of `PW_τ`. With `\|f(z)\| ≤ C e^{τ\|Im z\|}` the critical density is `τ/π` (the zeros of `sin τz`), not `2τ` (Theorem 2.1) nor `τ` (Theorems 2.2, 2.3); three of the six statements are false as printed (`theorem2_1_printed_false`, `theorem2_2_printed_false`, `theorem2_3_printed_false`). Least change: define `PW_τ` by `\|f(z)\| ≤ C e^{πτ\|Im z\|}` and write `τ` for `2τ` in Theorem 2.1. |
| N-02 | 68 | T | `D̄(Λ) = limsup_{r → 0} n_Λ(r)/2r`: it must be `r → ∞`. |
| N-03 | 69 | E | `‖S_A(Λ)‖ = ∑ (b_k - a_k)²/a_k²` is infinite when some `a_k = 0`, and this happens for `A < 1/λ` as soon as `λ ∈ Λ`: the density would be at least `1/λ` for each `λ ∈ Λ`, and Theorem 2.1 would fail because of one point (`bmDensityPosPrinted_counterexample`). It must not depend on finitely many points: use `∑ (b_k - a_k)²/(1 + a_k)²`. |
| N-04 | 70 | T | "the critical case where `D⁺_BM(Λ) = D⁻_BM(Λ) = τ`": the densities are `D^±_BN`. |
| N-05 | 71 | E | The entropy is printed with `log (2/π)\|I_k\| + 1`; it must be `log (2π/\|I_k\|) + 1`. With the printed one `κ̂(E) → -∞` for the `N`-th roots of unity, and `D_K(Λ) = ∞` for every `Λ`, even `Λ = ∅` (`densityOfEntropy_entropyPrinted`). |
| N-06 | 72 | E | "more easily `g(0, y, F(E)) ≥ c(1 - \|y\|)` for `\|y\| > 1/2`" is false: `g` vanishes on `∂F(E)`, and near a point of `E` the region `F(E)` has a corner of angle less than `π`, where `g` decays faster than `1 - \|y\|`. One has to use a larger region, tangent to the circle at `E`, for instance `1 - \|z\| > c d(z, E)^{1+ε}`; the integral of `log 1/(1-\|z\|²)` is still controlled by `κ̂(E)`. |
| N-07 | 71–72 | S | With that region the potential theoretic proof gives the sharp constant, that is the first half of Theorem 2.5, and not only `D_K(Λ) ≤ Cτ` as in the sketch. Neither harmonic measure nor the Green function of the region is needed: the maximum principle and explicit Poisson integrals are enough (blueprint M11). |
| N-08 | 71–72 | C | (2.2) and the equations `Δu = μ`: the measure must be normalised, `u(0) = ∫u dω - (1/2π)∫g Δu`, and `Δ log\|f\| = 2π∑δ_λ` (with multiplicities). So `f` with `u = log\|f\|` exists when `Δu = 2π∑_Λ δ_λ`, not `∑_Λ δ_λ`. The constant of `Δu = C∑δ_λ` is `C = 2π`. |
| N-09 | 71 | C | `u⁺ ≤ C log 1/(1-\|z\|²)` holds up to an additive constant (at `z = 0` the right side is `0`). For `f ∈ B_τ` the pointwise growth is `(τ + 1/2) log 1/(1-\|z\|) + O(1)`; the sharp `τ` comes from the growth in mean (blueprint M11, section 2). |
| N-10 | 74 | T | In the definition of `Ω(z, r)` and in Theorem 3.1 the disks removed must be closed, otherwise the set is not open; `D(z, r)` was defined as an open disk. |
| N-11 | 74 | C | Theorem 3.1: if `λ ∈ D(λ', c)` for some `λ' ≠ λ`, the harmonic measure has to be understood as `0`. This is the convention of the formalization (`harmonicMeasure_sphere_eq_zero_of_notMem`). |
| N-12 | 72 | E | "one has to think of `ρ²` as a sort of regularized `Δφ`": it is `ρ^{-2}`. |
| N-13 | 70 | C | `B_τ` needs `τ > 0`; the area measure is missing in the norm. |
| N-14 | 71 | C | In `D_K` the finite sets `E` are nonempty, and a point `λ = 0` must be left out of `σ(Λ, E)`. |
| N-15 | 72 | C | `Δ(τ\|Im z\|)` is `2τ` times the Lebesgue measure on the real line and `Δ(τ log 1/(1-\|z\|²))` is `4τ` times the invariant measure `(1-\|z\|²)^{-2}dA`: "`τ` times" is up to a constant. |
| N-16 | 74 | C | "positive when `Λ` is uniformly dense": the term is not defined. In Ortega-Cerdà–Seip (2004): `Λ` is separated and `𝔻 = ⋃ D(λ, r)` for some `r < 1`. |
| N-17 | 69 | C | The limits in the definition of `D^±_BN` exist, and the extrema are attained if `Λ` is separated (blueprint M03). |
| N-18 | 69–70 | C | "uniformly separated" (Theorem 2.2, p. 70) and "separated" are the same. |
| N-19 | 68–74 | T | Spelling: conection (pp. 67, 72), Nenvanlinna, acumulation (68), "This sequences", "in one wants" (69–70), Blashke (71), hamonic (72), charactrized, meaure (72), especulative (73), "a following result" (74); a parenthesis is not closed in "(doubling Laplacian, i.e." (72); "there is a function in `B_τ` such that `f(λ) = v_λ`" lacks `f` (70). |

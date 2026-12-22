# NOTEBOOK — MR2277823, Densities and harmonic measure

Mistakes, gaps, clarifications and possible simplifications found in the source while formalizing it. Pages are those of the journal.
Types: **E** error, **G** gap, **T** typo, **C** clarification, **S** simplification.

| Id | Page | Type | Entry |
|---|---|---|---|
| N-01 | 68–72 | E | The constants of Theorems 2.1–2.3 do not agree with the definition of `PW_τ`. With `\|f(z)\| ≤ C e^{τ\|Im z\|}` the critical density is `τ/π` (the zeros of `sin τz`), not `2τ` (Theorem 2.1) nor `τ` (Theorems 2.2, 2.3); three of the six statements are false as printed (`theorem2_1_printed_false`, `theorem2_2_printed_false`, `theorem2_3_printed_false`), the other three are true but not sharp. Least change: define `PW_τ` with type `πτ`, that is `\|f(z)\| ≤ C e^{πτ\|Im z\|}` (p. 68), write `τ` for `2τ` in Theorem 2.1, and `e^{πτ\|Im z\|}` for the growth on p. 72. |
| N-02 | 68 | T | `D̄(Λ) = limsup_{r → 0} n_Λ(r)/2r`: it must be `r → ∞`. |
| N-03 | 69 | E | `‖S_A(Λ)‖ = ∑ (b_k - a_k)²/a_k²` is infinite when some `a_k = 0`, and this happens for `A < 1/\|λ\|` as soon as `λ ∈ Λ`, `λ ≠ 0`: the density would be at least `1/\|λ\|`, and Theorem 2.1 would fail because of one point (`bmDensityPosPrinted_counterexample`). Use `∑ (b_k - a_k)²/(1 + a_k)²`, which gives the usual density. (To omit the intervals with `a_k = 0` would be wrong: `S_A = (0,∞)` would have size `0`.) |
| N-04 | 70 | E | "the critical case where `D⁺_BM(Λ) = D⁻_BM(Λ) = τ`": the densities are `D^±_BN`, and there are two separate critical cases, `D⁻_BN(Λ) = τ` for sampling and `D⁺_BN(Λ) = τ` for interpolation. |
| N-05 | 71 | E | The entropy is printed as `log (2/π)\|I_k\| + 1`; it must be `log (2π/\|I_k\|) + 1` (a misplaced brace in the TeX). With the reading `log((2/π)\|I_k\|) + 1` one has `κ̂(E) → -∞` for the `N`-th roots of unity, and `D_K(Λ) = ∞` for every `Λ`, even `Λ = ∅` (`densityOfEntropy_entropyPrinted`). With the other possible readings `κ̂` is bounded, and Theorem 2.5 fails too. |
| N-06 | 72 | E | "more easily `g(0, y, F(E)) ≥ c(1 - \|y\|)` for `\|y\| > 1/2`" is false: `g` vanishes on `∂F(E)`, and at a point of `E` the region `F(E)` has a corner of angle `π/2`, where `g` decays faster than `1 - \|y\|`. Another aperture does not help. One has to use a larger region, tangent to the circle at `E`, for instance `1 - \|z\| > c d(z, E)^{1+ε}`, `0 < ε ≤ 1`, with `c` small depending on `ε`; the integral of `log 1/(1-\|z\|²)` is still controlled by `κ̂(E)`. |
| N-07 | 71–72 | S | With that region the potential theoretic proof gives the sharp constant, that is the first half of Theorem 2.5, and not only `D_K(Λ) ≤ Cτ` as in the sketch. Neither harmonic measure nor the Green function of the region is needed: the maximum principle and explicit Poisson integrals are enough (blueprint M11). |
| N-08 | 71 | C | (2.2) depends on the normalisation of the Green function: if `g(0,ζ) ~ log 1/\|ζ\|`, a factor `1/2π` is missing before `∫g Δu`. In `Δu = C∑δ_λ`, `C = 2π`. |
| N-09 | 71 | C | `u⁺ ≤ C log 1/(1-\|z\|²)` holds up to an additive constant (at `z = 0` the right side is `0`). For `f ∈ B_τ` the pointwise growth is `(τ + 1/2) log 1/(1-\|z\|) + O(1)`; the sharp `τ` comes from the growth in mean (blueprint M11, section 2). |
| N-10 | 74 | T | In the definition of `Ω(z, r)` and in Theorem 3.1 the disks removed must be closed, otherwise the set is not open; `D(z, r)` was defined as an open disk. |
| N-11 | 74 | C | Theorem 3.1: if `λ ∈ D(λ', c)` for some `λ' ≠ λ`, the harmonic measure has to be understood as `0`. This is the convention of the formalization (`harmonicMeasure_sphere_eq_zero_of_notMem`). |
| N-12 | 72 | E | "one has to think of `ρ²` as a sort of regularized `Δφ`": it is `ρ^{-2}`. |
| N-13 | 68, 70 | C | `PW_τ` and `B_τ` need `τ > 0`; the area measure is missing in the norm of `B_τ`. |
| N-14 | 71 | C | In the supremum that defines `D_K` the sets `E` are finite. In Lean they must also be nonempty (`d(z, ∅) = 0` there), and a point `λ = 0` does not count in `σ(Λ, E)`. |
| N-15 | 72 | C | `Δφ` is `2πτ dx` on the real line for the Paley–Wiener space (after N-01) and `4τ (1-\|z\|²)^{-2} dA` for the Bergman space, not `τ` times the measures. The densities of Sections 2.1–2.4 are normalised with `(1/2π)Δφ`, in agreement with the `1/2π` of Theorem 2.6. |
| N-16 | 74 | C | "positive when `Λ` is uniformly dense": the term is not defined. In Ortega-Cerdà–Seip (2004): `Λ` is separated and `𝔻 = ⋃ D(λ, r)` for some `r < 1`. |
| N-17 | 69 | C | The limits in the definition of `D^±_BN` exist for every `Λ`, and the minimum is always attained; the maximum is attained if `Λ` is separated (blueprint M03). |
| N-18 | 69, 70 | C | "uniformly separated" (Theorem 2.2 and Section 2.3) and "separated" are the same. |
| N-19 | 67–75 | T | Language and spelling: conection (67, 72), Nenvanlinna, acumulation (68), "This sequences" (69), "in one wants" (70), Blashke (71), hamonic, charactrized, meaure, viceversa (72), especulative (73), "a following result" (74); "densities and its relation" (67); "lower or equal than", "how many points does `Λ` have", "an holomorphic" (68); `f → {f(λ)}` for `f ↦ {f(λ)}` (69); "To each set `E` we associate to it", "the Beurling-Malliavin almost describes" (71); "the zeros sequences", "in the case of the Paley-Wiener case" (72); a parenthesis is not closed in "(doubling Laplacian, i.e." (72); "The following theorem proved in [8] is" (73); "is proved with a direct proof" (74); "bargmann-fock" (75). |
| N-20 | 71–72 | E | "Take any of the star shaped regions `F(E)`. Then (2.2)": if a complementary arc of `E` has length `≥ 2π/3` (always when `E` has at most three points), `0` is not an interior point of `F(E)`, and `g(0, ·)` and `ω(0, ·)` are not defined. The region of N-06 contains a neighbourhood of `0`. |
| N-21 | 72 | E | "for any solution `u` of `Δu = ∑_Λ δ_λ` there is an holomorphic function `f` such that `u = log\|f\|`": it must be `Δu = 2π∑_Λ δ_λ` (`u = (1/2π)log\|z\|` is not of this form), and the domain must be simply connected. |
| N-22 | 71 | G | (2.2) is used for a function `u` that is unbounded near `E ⊂ ∂F(E)`; one needs an exhaustion, for instance the regions with `d(z,E) + η`, `η → 0`. |
| N-23 | 71 | C | "`f(0) = 1`" is a normalisation: divide by `z^m` and by a constant. |
| N-24 | 68 | C | "we can move arbitrarily any finite number of points of `Λ`": to points that are different and do not belong to the rest of `Λ` (`isUniquenessPW_union_iff`). |
| N-25 | 68 | C | In the definition of `S_A(Λ)` the letter `τ` is a variable, and it is the type in the rest of the section. |
| N-26 | 69–70 | C | Beurling's theorems are for functions bounded on `ℝ`, with necessary and sufficient strict inequalities. Theorems 2.2 and 2.3 are their `L²` versions; the necessity is usually attributed to H. J. Landau (1967). |
| N-27 | 70 | T | "for all `f ∈ B_τ`" is missing in the definition of sampling sequences, whose display ends with a full stop before "and"; "there is a function in `B_τ` such that `f(λ) = v_λ`" lacks `f`; in `D^±_S` the terms `1 - ρ(z,λ)` need parentheses. |
| N-28 | 71 | C | "The zeros are the sequences such that `D_K(Λ) < ∞`" uses also that the subsets of zero sets are zero sets. |
| N-29 | 72–73 | C | `Δφ ≠ 0` is needed for `ρ(z)` to exist; sampling and interpolating sequences for `F_φ` are not defined (they are in Marco–Massaneda–Ortega-Cerdà). |
| N-30 | 72 | T | In `∫ log 1/(1-\|z\|²) dω(0,ζ)` the variable must be `ζ`. |
| N-31 | 73–74 | C | "`Ω(z,r)` is a finitely connected domain" for `r` close to `1`; "sublevel sets of the Green function" are superlevel sets if `g > 0`; "comparable" in the last paragraph means equal. |
| N-32 | 75 | C | Reference [9] appeared in Math. Ann. **335** (2006) (MR2217685). |

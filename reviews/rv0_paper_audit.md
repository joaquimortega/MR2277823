# rv0 — Audit of the paper (MR2277823), of NOTEBOOK N-01…N-19 and of `Defs.lean`

Sources: `literature/2006MSJapan.pdf` (all 10 pages, read as rendered images; formulas not taken from extracted text). "l. n" is a line of `literature/matsue.tex`, whose body has the same words and formulas as the print.
Cross-checks: Beurling's Collected Works II (balayage, Theorem 5; interpolation on an interval, Theorem 1), Seip's book (Chapter 3, Theorem 6; Chapter 5), MR2086705, MR2006561. The other quoted theorems (Beurling–Malliavin, Korenblum, Seip 1995, GGJ) were checked from memory and by examples, not against the original papers.

**Verdict.** Theorems 2.4, 2.5 (with the corrected entropy), 2.6, 3.1 and 3.2 are correctly quoted, up to the conventions below. Theorems 2.1–2.3 have wrong constants. The errors are N-01, N-03, N-05, N-06, N-12 and the new A-01, A-02, A-03.
No draft entry is refuted outright. N-01, N-04, N-08, N-13, N-14, N-15, N-17, N-18, N-19 need changes; N-03, N-05, N-06, N-10 need small precisions. `Defs.lean` is faithful to the corrected paper.

## 1. The draft entries

| Entry | Verdict | Check, and change needed |
|---|---|---|
| N-01 | right, **incomplete** | `sin(τ(z-a))/(z-a)` is in the printed `PW_τ`; by Plancherel `(π/τ)∑\|f(πk/τ)\|² = ∫\|f\|²` (checked numerically, `τ = 1.7`: 5.34071 = `πτ`). So `(π/τ)ℤ`, of density `τ/π`, is a set of uniqueness and of sampling: the converses in 2.1 and 2.2 fail. `ℤ/D` with `τ/π < D < τ` is not interpolating: the first half of 2.3 fails. The other three halves are true as printed but not sharp (`τ/π < τ < 2τ`), so "three of the six" is exact. Beurling has the same constant: `> a/π`, `< a/π` for type `a`. The correction must also change the words "type lower or equal than `τ`" to `πτ` (p. 68) and the growth `e^{τ\|Im z\|}` on p. 72 (A-01). The alternative (keep `PW_τ`, write `τ/π` in the three theorems and in the critical case) needs more changes; I agree with the choice made. |
| N-02 | right | p. 68, l. 143. |
| N-03 | right | If `A\|λ\| < 1` then `(0,\|λ\|) ⊂ S_A(Λ_±)`: computed for `{0.01} ∪ {20, 30, …}`: a component starts at `0` for `A = 99`, none for `A = 101`. Write `1/\|λ\|`, `λ ≠ 0`. Omitting the intervals with `a_k = 0` would be wrong: `S_A = (0,∞)` would get size `0`. With `(1+a_k)²` that case still gives `∞`, and otherwise the sum converges exactly when the sum over `a_k ≥ 1` with `a_k²` does (the intervals inside `(0,1)` have total length `≤ 1`). So it is the standard density. |
| N-04 | right, **incomplete** | See A-08: the two critical cases are separate. |
| N-05 | right | `N`-th roots of unity: printed value `log(4/N)+1` (N = 256: −3.16), corrected `log N + 1`. The TeX is `\log \frac 2\pi{\|I_k\|+ 1}` (l. 274), clearly a misplaced brace for `\frac{2\pi}{\|I_k\|}+1`. "`D_K = ∞` for every `Λ`" is for the reading `(log((2/π)\|I_k\|))+1`. For `log((2/π)\|I_k\|+1)` or `log((2/π)(\|I_k\|+1))` the entropy is bounded (between `log(2/π)` and `log 5`), so `D_K` is `0` for Blaschke sequences and `∞` for the others, and Theorem 2.5 still fails. Say so in one line. |
| N-06 | right, add constants | At `e ∈ E` the region is `1-\|z\| ≥ \|θ\|(1+o(1))`: a corner of angle `π/2`. It lies in a sector of angle `3π/4` near `e`; comparison with `r^{4/3}cos(4θ/3)` gives `g ≤ C\|y-e\|^{4/3}` on the radius, where `1-\|y\| = \|y-e\|`. Numerically (6th roots of unity, finite differences) `g/(1-\|y\|)` = 0.061, 0.029, 0.014, 0.007 at `1-\|y\|` = 0.148, 0.077, 0.039, 0.020: it tends to `0` linearly. A Stolz region with another aperture does not help (its angle is still `< π`), so a tangent region is needed. Add "`0 < ε ≤ 1` and `c < 1/4`" (then it contains `F(E)` and a neighbourhood of `0`; the lower bound for `g` on `F(E)` needs `c` small depending on `ε`). See also A-02, which the same region repairs. |
| N-07 | no objection | The constant is the right one: for `Λ` with `D^±_S = α`, `σ(Λ,E) = α log N + O(1)` on `N`-th roots of unity and `κ̂ = log N + 1`. The proof in M11 is left to rv2. |
| N-08 | right in substance, **split it** | (a) (2.2): test in the disk with `u = log\|(a-z)/(a(1-āz))\|`: `u(0) = 0`, `∫u dω = log 1/\|a\|`, `∫gΔu = 2π log 1/\|a\|`. So `1/2π` is needed if `g ~ log 1/\|z\|`, but (2.2) is right as printed if `g ~ (1/2π)log 1/\|z\|`; the paper fixes no normalisation: type C. (b) `Δu = C∑δ_λ` is right, with `C = 2π`. (c) `Δu = ∑_Λ δ_λ` is false: type E, see A-03. |
| N-09 | right | If `f'(0) ≠ 0`, `u⁺` is of order `\|z\|` near `0` in some direction and the right side of order `\|z\|²`: no `C` works without an additive constant. The constant is absorbed later since `κ̂(E) ≥ 1`. |
| N-10 | right | Smallest correction: one character, `ρ(z,w) ≤ r` in the definition of `D(z,r)` (l. 424), as in Ortega-Cerdà–Seip (2004). `D(z,r)` is used only in these two places. |
| N-11 | right | The sentence is needed only for `c` not smaller than the separation constant. |
| N-12 | right | `φ = a\|z\|²`: `μ(D(z,r)) = 4πa r²`, so `ρ^{-2} = 4πa = πΔφ`. Agrees with MR2006561. |
| N-13 | right, **add** | `PW_τ` also needs `τ > 0` (p. 68, "a finite set cannot be a uniqueness set"). For `τ ≤ 0`, `B_τ = {0}`. |
| N-14 | **rewrite** | In the paper `E = ∅` is harmless (`F(∅) = ∅`, `σ = 0`); it must be excluded only in Lean, where `infDist z ∅ = 0`. What the text needs: "`E ⊂ 𝕋` finite" under the supremum; `z/\|z\|` is undefined at `z = 0`, so say whether `0 ∈ F(E)`; and `λ = 0` is left out of `σ`. |
| N-15 | right, **rewrite after N-01** | Checked: `Δ log 1/(1-\|z\|²) = 4/(1-\|z\|²)²` (finite differences: 9.18275 against 9.18274). With `e^{πτ\|Im z\|}` the first measure becomes `2πτ dx`. Better text: the relevant measure is `(1/2π)Δφ`; it is exactly `τ dx` on `ℝ`, and `(2τ/π)(1-\|z\|²)^{-2}dA` on the disk, for which the quotient of `D_S` tends to `τ`. So the critical densities of 2.1–2.5 agree with the `1/2π` of Theorem 2.6. |
| N-16 | right | – |
| N-17 | **sharpen** | The limits exist for every `Λ` (`min` superadditive, `max+1` subadditive). The minimum is always attained (integers); only the maximum needs a hypothesis, satisfied if `Λ` is separated. |
| N-18 | **page** | Theorem 2.2 is on p. **69**. "uniformly separated" occurs again on p. 70 (Section 2.3). |
| N-19 | **pages** | Heading: pp. 67–74 (the first "conection" is on p. 67). "in one wants" is on p. 70. More items in A-15. |

## 2. Missing entries

| Id | Page | Type | Printed → correction, and reason |
|---|---|---|---|
| A-01 | 68, 72 | E | "exponential type lower or equal than `τ`" (l. 102–103) → `πτ`; "growth `e^{τ\|Im z\|}`" in Section 2.5 (l. 337) → `e^{πτ\|Im z\|}`. Needed for N-01 to be consistent. |
| A-02 | 71–72 | E | "Take any of the star shaped regions `F(E)`. Then (2.2)": if a complementary arc of `E` has length `≥ 2π/3`, its midpoint `ζ` has `d(ζ,E) = 2 sin(\|I\|/4) ≥ 1`, so `F(E)` contains no point `rζ`, `r > 0`. Then `0` is not interior to `F(E)`, and `g(0,·,F(E))` and `ω(0,·)` are not defined. This holds for every `E` with at most three points; for `E = {1}`, `F(E) ⊂ {\|arg z\| < π/3} ∪ {0}`. Correction: the region of N-06 with `c < 1` contains a neighbourhood of `0`, because `d(0,E) = 1`. The definition of `D_K` is not affected. |
| A-03 | 72 | E | "for any solution `u` of `Δu = ∑_Λ δ_λ` there is an holomorphic function `f` such that `u = log\|f\|`" → `Δu = 2π∑_Λ δ_λ`. Example: `Λ = {0}`, `u = (1/2π)log\|z\|`, `e^u = \|z\|^{1/2π}` is not the modulus of a holomorphic function. It also needs a simply connected domain (true for `ℂ` and `𝔻`, but Section 3 is about Riemann surfaces): `log\|z\|/2` on an annulus is harmonic and is not `log\|f\|`. In the other direction, `f ≢ 0`. |
| A-04 | 71 | G | (2.2) is applied to a `u` that is unbounded near the points of `E ⊂ ∂F(E)`, and `F(E)` is not open (`≤`). One needs an exhaustion, or a region at a positive distance from the circle (the formalization uses `d(z,E)+η`). |
| A-05 | 71 | C | "`f(0) = 1`" is a normalisation: divide by `z^m` and by a constant. |
| A-06 | 68 | C | "we can move arbitrarily any finite number of points": the new points must be distinct and outside the rest of `Λ`. In `PW_1` (corrected) `ℤ` is a uniqueness set, and moving `0` to `1` gives `ℤ∖{0}`, which is not (`sin πz/πz`). |
| A-07 | 68 | C | In the definition of `S_A(Λ)`, `τ` is a variable, while it is the type in the same section. Use `s`. |
| A-08 | 70 | C | "the critical case where `D⁺ = D⁻ = τ`" → "the critical cases `D⁻_BN(Λ) = τ` (sampling) and `D⁺_BN(Λ) = τ` (interpolation)". With `τ = 1`, `Λ = {k < 0} ∪ {k/2 : k ≥ 0}` has `D⁻ = 1`, `D⁺ = 2`: Theorem 2.2 does not decide it, and it is not in the printed case. |
| A-09 | 69–70 | C | Beurling's theorems in [1] are for functions of type `a` bounded on `ℝ`, with strict inequalities that are necessary and sufficient. The statements for `PW_τ` are their `L²` versions; the necessity in `L²` is usually credited to Landau (1967), who is not cited. |
| A-10 | 70 | T | The display of the sampling condition ends with a full stop and the sentence goes on with "and"; "for all `f ∈ B_τ`" is missing there. In `D^±_S`, `∑ 1-ρ(z,λ)` → `∑ (1-ρ(z,λ))`. |
| A-11 | 71 | C | "The zeros, in view of Theorem 2.5, are the sequences such that `D_K(Λ) < ∞`": the theorem gives `f ≢ 0` with `Λ ⊂ Z(f)`. One also uses that subsets of zero sets are zero sets (Horowitz, Korenblum). Zeros are counted with multiplicity. |
| A-12 | 72–73 | C | `Δφ ≠ 0` is needed for `ρ(z)` to exist. Sampling and interpolating sequences for `F_φ` are not defined: `sup_ℂ\|f\|e^{-φ} ≲ sup_Λ\|f\|e^{-φ}`, and data with `v_λe^{-φ(λ)}` bounded (MR2006561, `p = ∞`). |
| A-13 | 72 | T | `∫ log 1/(1-\|z\|²) dω(0,ζ)`: the variable must be `ζ`. |
| A-14 | 73–74 | C | "`Ω(z,r)` is a finitely connected domain" holds for `r` close to `1`, depending on the separation constant, when the disks are disjoint. P. 73: with the positive Green function of p. 72, "sublevel sets" are superlevel sets. P. 74, last paragraph: "comparable" is "equal in the limit" (Theorem 3.2). |
| A-15 | 67–75 | T | Language. 67: "densities and its relation" → "their". 68: "The Paley-Wiener `PW_τ` space"; "lower or equal than" → "at most"; "how many points does `Λ` have" → "`Λ` has"; "an holomorphic" (also 72). 69: "`f → {f(λ)}`" → `f ↦`; "the restriction … is onto?" → "is the restriction … onto?". 71: "To each set `E` we associate to it"; "the Beurling-Malliavin almost describes" lacks "density"; "refinement of Seip … of a previous work" → "refinement by Seip". 72: "the zeros sequences"; "viceversa"; "Bergman-space"; "in the case of the Paley-Wiener case". 73: "The following theorem proved in [8] is". 74: "Garnett Gehring and Jones" lacks a comma; "is proved with a direct proof". 75: "bargmann-fock" in [9]. |
| A-16 | 75 | C | [9] appeared in Math. Ann. (2006), it is MR2217685 (sibling project). [12] appeared later under another title, I believe in Rev. Mat. Iberoam. 24 (2008); check before citing. |

**PDF against TeX.** The body (Sections 1–3) has no difference of wording or formula: the TeX was compiled and compared word by word and page by page. The differences are only in the front matter, the bibliography style and the final address. Full list in the local file `scratch/rv0_tex_differences.md`.

## 3. `Defs.lean`

Faithful to the corrected paper; no blocker, no major finding. Points checked:
* `bmSet`, `bmSize`: `n_Λ(s)-n_Λ(t) = #(Λ∩(t,s])` is right for `[-r,r]` and `Λ ⊂ (0,∞)`; `S_A` is open; `(0,∞)` has size `∞`; in `bmSizePrinted` a component with infimum `0` gives `x/0 = ∞`, since components of the open set `S_A` are not degenerate.
* `flower`: at `z = 0`, `z/‖z‖ = 0` and `infDist 0 E = 1 ≤ 1`, so `0 ∈ flower E`, with weight `log(1/0) = 0`: harmless, and documented. `E.Nonempty` is necessary in `densityOfEntropy`, because `flower ∅ = 𝔻`.
* `arcLength`: the set contains `2π`, so the infimum is a minimum and `{e}` gives `2π`. `d` is the chordal distance; the paper does not say which one it uses.
* `HMD`: closed disks, `log 1/(1-r)`, `z ∈ 𝔻` for `D⁻_h` and `z ∈ Λ` for `D⁺_h`: as on p. 74 with N-10.
* `bnLowerDensity`, `bnUpperDensity`, `MemPW`, `MemBergman`, `IsInterpolatingHInf`: as in the paper, with N-01.

Minor:
1. `bmDensity` is also defined for `Λ` with finite accumulation points, where it can be small although `Λ` is a uniqueness set (`Λ = {1 - 1/n}`: `S_A ⊂ (0,1)`, density `0`). The paper excludes them on p. 68. Say so in the docstring; every statement that uses `bmDensity` as a lower bound needs `Λ` locally finite, as `classicalDensity_le_bmDensity` has.
2. `IsSamplingPW` does not include separation, while the paper calls only separated sequences sampling: keep `IsSeparatedReal` as a hypothesis of Theorem 2.2.
3. There is no definition of sampling for `B_τ`, so the second half of Theorem 2.4 is not even stated. `blueprint/README.md` says what is proved of 2.4; the final README should also say that this half is not stated.
4. In the docstring of `entropyPrinted`, say which reading of the printed formula it is (N-05).

# M06 — Interpolation in `PW_τ`: Theorem 2.3 (`Interpolation.lean`)

**Paper**: Theorem 2.3, p. 70 (quoted from Beurling). **Depends on**: M01, M02, M03, M05. **Used by**: M13.

## 1. Sufficiency
```lean
/-- The sufficient condition of Theorem 2.3. -/
theorem isInterpolatingPW_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : IsInterpolatingPW τ Λ
```
Choose `D` with `D⁺_BN(Λ) < D < τ`, `D > 0`, and `ε = τ - D`. Let `L, δ` be the constants of `exists_enumeration_of_bnUpperDensity_lt` for `D`, and `C` that of `exists_lagrange` for `D, L, δ, ε`.
**Claim**: there is `K` such that for every finite `S ⊆ Λ` and `v : ℝ → ℂ` there is `f ∈ PW_τ` with `f = v` on `S` and `∫|f|² ≤ K ∑_{a∈S}|v(a)|²`.
For `b ∈ S` let `γ^b` be the enumeration of `Λ - b`; let `N` be so large that every `a - b`, `a ≠ b` in `S`, is `γ^b_k` with `0 < |k| ≤ N` (finitely many pairs), and `g_b` the Lagrange function. `f(z) = ∑_{b∈S} v(b) g_b(z - b)`. `f(a) = v(a)`.
`f` is entire, of type `π(D+ε) = πτ`: `|f(z)| ≤ ∑|v(b)| C e^{πτ|y|}`. On `ℝ`, `|f(x)| ≤ C∑_b |v(b)| w(x - b)`, `w(x) = (1+|x|)^{-2}`; by Cauchy–Schwarz
`|f(x)|² ≤ C² (∑_b w(x-b)) ∑_b |v(b)|² w(x-b)`, `∑_{b∈Λ} w(x - b) ≤ C_Λ` uniformly in `x` (separation), `∫w = 2`. So `∫|f|² ≤ 2C²C_Λ ∑|v(b)|²`. ∎
*Conclusion*: let `∑_Λ|v|² = V < ∞`. In `H = PWDensity τ` with `k_a = evalVec τ a` (`a ∈ Λ`), the finite subproblems `⟪k_a, φ⟫ = v(a)` have solutions with `2π‖φ‖² = ∫|f|² ≤ KV` (`MemPW.exists_density`, `lintegral_pwFun`,
`inner_evalVec`). `exists_forall_inner_eq` gives `φ` for all of `Λ`, and `f = pwFun τ φ`.
*Lean*: `exists_forall_inner_eq` over `ι = Λ` (subtype), or `ι = ℝ` restricted; `∑_{b∈S} w(x - b) ≤ C_Λ`: the points `b` with `mδ ≤ |x - b| < (m+1)δ` are at most 4 for each `m` (or compare with an integral over disjoint intervals of length `δ`: `w(x-b) ≤ C ∫_{|y-b|<δ/2} w(x-y) dy`, which is quicker).

## 2. Uniform solutions
```lean
/-- If `Λ` is interpolating, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions with
uniformly bounded norms (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingPW (hτ : 0 ≤ τ) (h : IsInterpolatingPW τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ φ : PWDensity τ, ‖φ‖ ≤ C ∧ pwFun τ φ b = 1 ∧
      ∀ a ∈ Λ, a ≠ b → pwFun τ φ a = 0
```
Let `X = PWDensity τ`, `Y = ℓ²(Λ)` (`lp (fun _ : Λ ↦ ℂ) 2`), and `Γ = {(φ, v) ∈ X × Y : pwFun τ φ a = v(a) ∀ a ∈ Λ}`, a closed subspace (evaluations are continuous on `X` by `inner_evalVec`, and on `Y` by `lp.norm_apply_le_norm`), so a Banach space. The
projection `Γ → Y` is continuous, linear, and onto because `Λ` is interpolating (`MemPW.exists_density`). By the open mapping theorem (`ContinuousLinearMap.exists_preimage_norm_le`) there is `C` such that the unit vector `δ_b` (`lp.single`, norm 1)
is the image of `(φ, δ_b)` with `‖φ‖ ≤ C`. ∎ (No separation needed.)

## 3. Necessity
```lean
/-- The necessary condition of Theorem 2.3. -/
theorem bnUpperDensity_le_of_isInterpolatingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsInterpolatingPW τ Λ) : bnUpperDensity Λ ≤ ENNReal.ofReal τ

/-- **Theorem 2.3** (Beurling). Let `Λ` be a separated real sequence. If `D⁺_BN(Λ) < τ`, then `Λ` is
an interpolating sequence for `PW_τ`; if `Λ` is an interpolating sequence for `PW_τ`, then
`D⁺_BN(Λ) ≤ τ`. -/
theorem theorem2_3 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (bnUpperDensity Λ < ENNReal.ofReal τ → IsInterpolatingPW τ Λ) ∧
      (IsInterpolatingPW τ Λ → bnUpperDensity Λ ≤ ENNReal.ofReal τ)
```
Let `C` be the constant of section 2, `e_k` the basis of `exists_latticeBasis`, `k_a = evalVec τ a`, of norm `√(2πτ)`. For `a ∈ ℝ`, `⟪e_k, k_a⟫ = (2πτ)^{-1/2} ⟪evalVec τ (k/τ), evalVec τ a⟫ = (2πτ)^{-1/2} ∫_{-πτ}^{πτ} e^{is(k/τ - a)} ds`, of modulus
`≤ (2πτ)^{-1/2} · 2/|k/τ - a|`. So for `R > 0`, `∑_{|k/τ - a| ≥ R} |⟪e_k, k_a⟫|² ≤ (4/2πτ) ∑_{|k/τ-a|≥R} |k/τ - a|^{-2} ≤ C'/R` for `R ≥ 1/τ`, uniformly in `a`.
Fix `η ∈ (0,1)` and `R` with `C √(C'/R) ≤ η`. Let `J = (x, x + r)`, `S = Λ ∩ J` (finite, `n` points) and `J' = {k : k/τ ∈ (x - R, x + r + R)}`, `#J' ≤ τ(r + 2R) + 1` (M03, `abs_ncard_lattice_sub_le`; `TauCeti.paleyWienerFunction_cexp_mul` gives `⟪evalVec x, evalVec a⟫` explicitly). For `a ∈ S`,
`‖k_a - ∑_{k∈J'}⟪e_k,k_a⟫e_k‖² = ∑_{k∉J'}|⟪e_k,k_a⟫|² ≤ C'/R`. With `F_b = φ_b` of section 2, `card_mul_le_of_biorthogonal` gives `n(1 - η) ≤ τ(r + 2R) + 1`. So `n(x, r) ≤ (τ/(1-η)) r + C''` for all `x, r`, and
`D⁺_BN ≤ τ/(1-η)` by `bnUpperDensity_le_of_forall`; let `η → 0`. ∎ `theorem2_3` puts both together.

## 4. Not a uniqueness set
```lean
/-- A separated sequence with `D⁺_BN(Λ) < τ` is not a uniqueness set for `PW_τ`. -/
theorem not_isUniquenessPW_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : ¬ IsUniquenessPW τ Λ
```
Choose `x ∉ Λ` (`Λ` is countable, or separated so not all of `ℝ`). `Λ' = Λ ∪ {x}` is separated (`Λ` is closed and discrete, so `d(x, Λ) > 0`: if `Λ` is `δ`-separated at most one point is in `(x - δ/2, x + δ/2)`), and `D⁺(Λ') = D⁺(Λ) < τ` since the
counts grow by at most `1` (`upperCount Λ' r ≤ upperCount Λ r + 1/r`; use `tendsto_upperCount`, or `limsup_add_le`). By section 1 there is `f ∈ PW_τ` with `f(x) = 1`, `f = 0` on `Λ`. ∎

## Implementation notes
* The Lagrange functions of the points of a finite set are collected in `exists_lagrange_family`; the finite problem is `exists_finite_interpolation`.
* In section 3 the coefficients `⟪e_k, k_a⟫` come from `pwFun_evalVec` (M01), and the tail of `∑|k - u|⁻²` is bounded by a telescoping sum (`sum_inv_sq_le`).
* The separation of `Λ` is used in the necessary condition only to know that `Λ` has finitely many points in an interval. In section 4 the count is `bnUpperDensity_insert_le` (M03).

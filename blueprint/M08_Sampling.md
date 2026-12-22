# M08 — Sampling in `PW_τ`: Theorem 2.2 (`Sampling.lean`)

**Paper**: Theorem 2.2, p. 69 (quoted from Beurling). **Depends on**: M01, M02, M03, M07. **Used by**: M13.

## 1. Sufficiency
```lean
/-- The sufficient condition of Theorem 2.2. -/
theorem isSamplingPW_of_lt_bnLowerDensity (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal τ < bnLowerDensity Λ) : IsSamplingPW τ Λ
```
The upper inequality `∑_Λ|f|² ≤ C∫|f|²` is `exists_tsum_le_lintegral`. For the lower one let `t > τ` with `ofReal t < D⁻_BN(Λ)`, `K` the constant of `exists_norm_le_mul_of_lt_bnLowerDensity` for `t`, `ε = t - τ`, and `s(z) = sinc(εz)`: entire, `s(0) = 1`, `|s(z)| ≤ e^{πε|Im z|}`, `∫_ℝ|s|² = 1/ε < ∞`.
Let `f ∈ PW_τ` and `x ∈ ℝ`. `F(z) = f(z) s(z - x)` has type `πt` and is bounded on `ℝ`. So
`|f(x)| = |F(x)| ≤ K sup_{a∈Λ} |f(a)||s(a - x)| ≤ K (∑_{a∈Λ} |f(a)|²|s(a - x)|²)^{1/2}` (the sum is finite because `∑_Λ|f(a)|² < ∞`, `|s| ≤ 1` on `ℝ`). Square and integrate in `x`, with Tonelli (`lintegral_tsum`): `∫|f|² ≤ K² ∑_a |f(a)|² ∫|s(a - x)|² dx = (K²/ε) ∑_a|f(a)|²`. ∎
*Lean*: `s` = a function of `PW_ε` from M01 (`pwFun ε` of a constant density, normalised so that `s(0) = 1`); then its square integral is finite by `MemPW.memLp`, and only `|s(x)| ≤ C` on `ℝ` is needed. `C` of the definition is the maximum of the two constants.

## 2. Uniform localization
```lean
/-- If `Λ` is a sampling sequence, a function of the unit ball of `PW_τ` that vanishes on a long
part of `Λ` around `x` is small at `x`, uniformly in `x`. -/
theorem exists_radius_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℝ) (φ : PWDensity τ), ‖φ‖ ≤ 1 →
      (∀ a ∈ Λ, |a - x| ≤ R → pwFun τ φ a = 0) → ‖pwFun τ φ x‖ ≤ ε
```
Let `C` be the sampling constant: `∫|f|² ≤ C∑_Λ|f|²`. Suppose the claim fails for `ε`: for every `n ≥ 1` there are `x_n ∈ ℝ` and `φ_n`, `‖φ_n‖ ≤ 1`, with `f_n = pwFun τ φ_n` zero at the `a ∈ Λ`, `|a - x_n| ≤ n`, and `|f_n(x_n)| > ε`. Let `g_n(z) = f_n(z + x_n)`: the density is `ψ_n(s) = φ_n(s)e^{isx_n}`,
`‖ψ_n‖ ≤ 1`, `|g_n(0)| > ε`, `g_n = 0` on `Λ_n ∩ [-n, n]`, `Λ_n = Λ - x_n`. By weak compactness (a subsequence, or an ultrafilter `𝒰` on `ℕ` finer than `atTop`) `ψ_n ⇀ ψ`, `‖ψ‖ ≤ 1`; `g = pwFun τ ψ`; `g_n(x) = ⟪evalVec τ x, ψ_n⟫ → g(x)` for each real `x`, and `|g(0)| ≥ ε`. The convergence is uniform on
`[-A, A]`: `|g_n(x) - g_n(y)| ≤ ‖evalVec τ x - evalVec τ y‖ ≤ c|x - y|`, so the `g_n - g` are equi-Lipschitz (finite net).
**`g = 0`**: the translate `g(· - x_n)` belongs to `PW_τ`, so `∫|g|² ≤ C ∑_{a∈Λ}|g(a - x_n)|² = C ∑_{b∈Λ_n}|g(b)|²`. Fix `η > 0`. *Tail*: there is `A` with `∑_{b∈Λ_n, |b|>A}|g(b)|² ≤ η` for all `n`: by the local form of the inequality of M01, `|g(b)|² ≤ c∫_{|y-b|<δ/2}(|g|² + |g'|²)`, the intervals are disjoint and
`g, g' ∈ L²` (`c` depends on the separation `δ` only). *Main part*: `Λ_n ∩ [-A, A]` has at most `2A/δ + 1` points, on which `g_n = 0` for `n ≥ A`, so `|g(b)| ≤ sup_{[-A,A]}|g - g_n| → 0`. Hence `∫|g|² ≤ 2Cη`, for all `η`. So `g = 0`, contradiction. ∎
*Lean*: one can avoid the uniform convergence: the functions `x ↦ g_n(x) - g(x)` are Lipschitz with constant `c` and tend to `0` pointwise; along `𝒰`, for a finite `c⁻¹√η'`-net. Alternatively use strong tools: `g_n → g` locally uniformly by `tendstoLocallyUniformly` from equicontinuity
(`Filter.Tendsto`, `UniformEquicontinuous`). `x_n`-dependence of `R`: the statement asks `R` uniform in `x`, which is the point. The local inequality should be proved as a private lemma here if M01 does not export it: for `a ∈ ℝ`, `ρ > 0`, `|g(a)|² ≤ (1/ρ)∫_{|y-a|<ρ}|g|² + 2ρ… `
(from `|g(a)| ≤ |g(y)| + ∫_{|s-a|<ρ}|g'|`).

## 3. Necessity
```lean
/-- The necessary condition of Theorem 2.2. -/
theorem le_bnLowerDensity_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) : ENNReal.ofReal τ ≤ bnLowerDensity Λ

/-- **Theorem 2.2** (Beurling). Let `Λ` be a separated real sequence. If `D⁻_BN(Λ) > τ`, then `Λ` is
a sampling sequence for `PW_τ`; if `Λ` is a sampling sequence for `PW_τ`, then `D⁻_BN(Λ) ≥ τ`. -/
theorem theorem2_2 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (ENNReal.ofReal τ < bnLowerDensity Λ → IsSamplingPW τ Λ) ∧
      (IsSamplingPW τ Λ → ENNReal.ofReal τ ≤ bnLowerDensity Λ)
```
Let `0 < ε < 1`, `ε' = ε √(2πτ)`, `R` from section 2 for `ε'`. Let `(x, x + r)` with `r > 2R`, `S = Λ ∩ (x, x + r)`, `J = {k : k/τ ∈ (x + R, x + r - R)}`, `#J ≥ τ(r - 2R) - 1`. For `k ∈ J`, `‖φ‖ ≤ 1` and `⟪evalVec τ a, φ⟫ = 0` for `a ∈ S`: the points `a ∈ Λ` with `|a - k/τ| ≤ R`… belong to `S` (take `R` slightly
smaller or open intervals: `|a - k/τ| ≤ R` and `k/τ ∈ (x+R, x+r-R)` give `a ∈ (x, x+r)`), so `|pwFun τ φ (k/τ)| ≤ ε'`, i.e. `|⟪e_k, φ⟫| ≤ ε`. `card_mul_le_of_forall_orthogonal`: `(τ(r - 2R) - 1)(1 - ε²) ≤ #S`. So `n(x, r) ≥ τ(1-ε²) r - C` (also for `r ≤ 2R`, with `C` large; if `S` is infinite there is nothing to
prove, but `Λ` is separated). By `le_bnLowerDensity_of_forall` `D⁻_BN ≥ τ(1 - ε²)`; `ε → 0`. ∎

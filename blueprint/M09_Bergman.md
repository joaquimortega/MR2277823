# M09 — Interpolation in the Bergman space (`Bergman.lean`)

**Paper**: Theorem 2.4, p. 70 (quoted from Seip). Only `Λ` interpolating ⟹ `D⁺_S(Λ) ≤ τ` is formalized. **Depends on**: `Defs`, `Holomorphic`; `HMD` (`Disc`, `Sums`, `Density`, `HarmonicDensity`); Tau Ceti `Complex.JensenFormula`. **Used by**: M11 (the pointwise bound).

`dm = (1 - |z|)^{2τ-1} dA` on `𝔻`; `‖f‖² = ∫|f|² dm`.

## 1. Pointwise bound and uniform solutions
```lean
/-- The mean value bound on the disk `D(z, (1 - |z|)/2)`, with the weight of `B_τ`. -/
theorem exists_enorm_sq_le_setLIntegral (τ : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤
        C * ∫⁻ w in ball z ((1 - ‖z‖) / 2),
          ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 1))

/-- The mean value bound: `|f(z)|² ≤ C (1 - |z|)^{-(2τ+1)} ‖f‖²` in `B_τ`. -/
theorem exists_enorm_sq_le_bergman (τ : ℝ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤ C * bergmanNormSq τ f

/-- If `Λ` is interpolating for `B_τ`, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions
with `‖f‖² ≤ C (1 - |b|)^{2τ+1}` (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingBergman (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ f : ℂ → ℂ, MemBergman τ f ∧ f b = 1 ∧
      (∀ a ∈ Λ, a ≠ b → f a = 0) ∧
      bergmanNormSq τ f ≤ ENNReal.ofReal (C * (1 - ‖b‖) ^ (2 * τ + 1))
```
* *Pointwise bound* (local version, valid for every real `τ`; the second one is a corollary by `lintegral_mono_set`; Tau Ceti `AnalyticOnNhd.norm_rpow_le_setAverage_ball`): `δ = 1 - |z|`, `B = D(z, δ/2)`: `|f(z)|² ≤ (4/πδ²)∫_B |f|² dA` (mean value and Cauchy–Schwarz, or `norm_rpow_le_setAverage_ball`), and `1 - |w| ∈ [δ/2, 3δ/2]` on `B`, so `(1-|w|)^{2τ-1} ≥ c_τ δ^{2τ-1}` with `c_τ = min((1/2)^{2τ-1}, (3/2)^{2τ-1})`. So `|f(z)|² δ^{2τ+1} ≤ (4/πc_τ)‖f‖²`.
* `X` = the closed subspace of `L²(m)` of the classes with a holomorphic representative. *Closed*: if `f_n → F` in `L²(m)`, `f_n` holomorphic, the pointwise bound applied to `f_n - f_k` shows that `(f_n)` is Cauchy uniformly on compact subsets of `𝔻`; the limit `f` is holomorphic
  (`TendstoLocallyUniformlyOn.differentiableOn`) and equals `F` a.e. (an a.e. convergent subsequence). `Y = ℓ²(Λ)` with values `u(a) = v(a)(1-|a|)^{τ+1/2}`. `Γ = {(f, u) ∈ X × Y : f(a)(1-|a|)^{τ+1/2} = u(a)}`, closed because `f ↦ f(a)` is continuous on `X`. `Γ → Y` is onto since `Λ` is interpolating; by the open mapping
  theorem there is `C'` such that `δ_b` has a preimage of norm `≤ C'`: `f_b(b) = (1-|b|)^{-(τ+1/2)}`, `f_b = 0` on `Λ \ {b}`. Then `f = (1-|b|)^{τ+1/2} f_b`.
  *Lean*: a variant that avoids the space `X`: Baire on `Y`. Let `Y_n = {u ∈ Y : ∃ f holomorphic, ‖f‖ ≤ n, f(a)(1-|a|)^{τ+1/2} = u(a)}`; `⋃Y_n = Y`; `Y_n` is closed (Montel and Fatou: `‖f_k‖ ≤ n` ⟹ locally bounded ⟹ a locally uniform limit, `‖f‖ ≤ liminf`). By Baire some `Y_n` contains a ball; it is convex and symmetric, so it contains a ball centred at
  `0`. (`nonempty_interior_of_iUnion_of_closed`.) This uses only Montel (`HolomorphicFunctions.Montel.Basic`) and `lintegral_liminf_le`. Choose either.

## 2. Jensen's formula
```lean
/-- Jensen's formula in invariant form: for an interpolating sequence the sums
`∑ log (s / ρ(a, b))` over the points at distance less than `s` from a point `b` of the sequence are
at most `τ log (1/(1 - s)) + C`. -/
theorem exists_sum_log_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, ∀ b ∈ Λ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ a ≠ b ∧ HMD.rho a b < s) →
      ∑ a ∈ F, Real.log (s / HMD.rho a b) ≤ τ * Real.log (1 / (1 - s)) + C
```
Let `b ∈ Λ`, `f` as in section 1, `φ(w) = mob b w = (b - w)/(1 - b̄w)` (involution, `φ(0) = b`), `F = f ∘ φ`: holomorphic in `𝔻`, `F(0) = 1`. Change of variables `z = φ(w)`, `dA(z) = |φ'(w)|² dA(w)`, `|φ'(w)| = (1-|b|²)/|1-b̄w|²`, `1-|φ(w)|² = (1-|b|²)(1-|w|²)/|1-b̄w|²`. As `1-|z| ≤ 1-|z|² ≤ 2(1-|z|)`,
`(1-|φ(w)|)^{2τ-1} ≥ c (1-|φ(w)|²)^{2τ-1}`, so
`C(1-|b|)^{2τ+1} ≥ ‖f‖² ≥ c∫|F|² (1-|b|²)^{2τ+1}(1-|w|²)^{2τ-1}|1-b̄w|^{-(4τ+2)} dA(w) ≥ c 2^{-(4τ+2)}(1-|b|)^{2τ+1}∫|F|²(1-|w|²)^{2τ-1}dA`.
Hence `∫_𝔻 |F|²(1-|w|²)^{2τ-1}dA ≤ C₁`, `C₁` independent of `b`. Let `A(r) = (1/2π)∫|F(re^{iθ})|²dθ`, nondecreasing in `r` (subharmonicity; or avoid monotonicity, below). For `s < 1`, on `s < r < (1+s)/2` one has `1 - r² ≃ 1 - s`, so `C₁ ≥ c(1-s)^{2τ-1}·((1-s)/2)·s·inf A`, i.e. there is `r ∈ (s, (1+s)/2)` with `A(r) ≤ C₂(1-s)^{-2τ}` when `s ≥ 1/2`;
(for `s < 1/2` use `s = 1/2`, and the sum increases). By Jensen's formula on `|w| = r` and Jensen's inequality for the concave `log` (`log|F|² ≤ |F|²/λ - 1 + log λ`, `λ = A(r)`, integrates to `≤ log A(r)`: no abstract convexity needed),
`∑_{F(ζ)=0, 0<|ζ|<r} log(r/|ζ|) ≤ (1/2π)∫log|F(re^{iθ})|dθ - log|F(0)| ≤ ½ log A(r) ≤ τ log(1/(1-s)) + C₃`.
For `a ∈ Λ`, `a ≠ b`, `ζ = φ(a)` is a zero of `F`, `|ζ| = ρ(a, b)`, `φ` injective. Since `s < r`, `log(s/ρ) ≤ log(r/ρ)`. ∎
*Lean*: `AnalyticOnNhd.circleAverage_log_norm`; terms `≥ 0`, divisor `≥ 1` at the zeros. Change of variables: `integral_image_eq_integral_abs_det_fderiv_smul` / `lintegral_image_eq_lintegral_abs_det_fderiv_mul`, with `s = 𝔻`, `f = mob b`, `mob b '' 𝔻 = 𝔻` (`mob_mem`, `mob_mob`), `mob_injOn`; the determinant of the real derivative `w ↦ cw` is `‖c‖²`
(`simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]`, as in `TauCeti/Analysis/Complex/RealChart.lean:134`; the ready-made Tau Ceti lemma in `Conformal/Area.lean` is not compiled).
*Jensen's inequality*: do not take `λ = A(r)`; take `λ = C₂(1-s)^{-2τ} > 0`, `A(r) ≤ λ`. Outside the finitely many zeros of `F` on `|w| = r`, `log|F|² ≤ |F|²/λ - 1 + log λ`, so the mean is `≤ log λ`. (At a zero Lean has `log 0 = 0` and the inequality may fail: use an a.e. inequality.)

## 3. The density
```lean
/-- **Theorem 2.4**, a part of the necessity: if the separated sequence `Λ` is interpolating for
`B_τ`, then `D⁺_S(Λ) ≤ τ`. (The theorem of Seip says that `D⁺_S(Λ) < τ`, and that this is
sufficient.) -/
theorem upperDensity_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : HMD.IsSeparatedSeq Λ)
    (h : IsInterpolatingBergman τ Λ) : HMD.upperDensity Λ ≤ ENNReal.ofReal τ

/-- The same condition in terms of harmonic measure: if the separated sequence `Λ` is interpolating
for `B_τ`, then `D⁺_h(Λ) ≤ τ`. -/
theorem upperHarmonicDensity_le_of_isInterpolatingBergman (hτ : 0 < τ)
    (hΛ : HMD.IsSeparatedSeq Λ) (h : IsInterpolatingBergman τ Λ) :
    HMD.upperHarmonicDensity Λ ≤ ENNReal.ofReal τ
```
Suppose `D⁺_S(Λ) > τ`; let `τ < β`, `ofReal β < D⁺_S(Λ)`. `HMD.exists_le_center`: there is `C` such that for `r` arbitrarily close to `1` there are `b ∈ Λ` and `F ⊆ {a ∈ Λ : 1/2 < ρ(a,b) < r}` finite with `β log(1/(1-r)) - C ≤ ∑_F green a b`. Now `green a b = log(1/ρ) = log(s/ρ) + log(1/s)`, with `s = r`. By section 2,
`∑_F log(r/ρ(a,b)) ≤ τ log(1/(1-r)) + C'`. The number of points: `#F ≤ C''/(1-r)` (`HMD.exists_card_le` for `mob b '' Λ`, `‖mob b a‖ = ρ(b,a)`, with `SepBy.image_mob`), and `log(1/r) ≤ (1-r)/r ≤ 2(1-r)`, so `#F log(1/r) ≤ 2C''`. So `(β - τ) log(1/(1-r)) ≤ C'''` for a sequence `r → 1`: contradiction. (`exists_le_center` is `∃ᶠ r in 𝓝[<] 1`; intersect with the eventual conditions `r ≥ 1/2` and `(β-τ) log(1/(1-r)) > C'''`. `a ≠ b` follows from `1/2 < ρ(a,b)` and `rho_self`.)
The second statement: `HMD.theorem3_1` (`D⁺_S = D⁺_h`; already half of it, `upperHarmonicDensity_le_upperDensity`, is enough). ∎

## Implementation notes
* `exists_dual_of_isInterpolatingBergman` is the variant with Baire's theorem on `ℓ²(Λ)`. The difference of the two solutions for the centre of a ball and for a point near it replaces convexity and symmetry.
* The derivative of `mob b` comes from Tau Ceti's `hasDerivAt_unitDiscMoebiusFormula`, its Jacobian from `ContinuousLinearMap.det_restrictScalars_smulRight_one`.
* No monotonicity of circle means is used: `exists_lintegral_circleMap_le` (polar coordinates and Chebyshev's inequality) gives a radius `r ∈ (s, (1+s)/2)` with a small mean. The mean is bounded by a constant `L ≥ e`, so that Jensen's inequality for `log` holds at the zeros too, without an a.e. argument.
* The second statement uses only `HMD.upperHarmonicDensity_le_upperDensity`.

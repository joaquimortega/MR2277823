# M01 — The Paley–Wiener space (`PaleyWiener.lean`)

**Paper**: pp. 68–69. **Depends on**: `Defs`; Tau Ceti `Analysis.Fourier.PaleyWiener.{Basic, Space, Converse}` (namespace `TauCeti`); Mathlib `Analysis.Fourier.AddCircle`,
`Analysis.Complex.PhragmenLindelof`. **Used by**: M04, M06, M07, M08, M13.

`PW_τ` is normalised by `|f(z)| ≤ C e^{πτ|Im z|}`. Write `t = πτ`, `I = (-t, t]`, `H = L²(I)`.

## 1. Densities
```lean
/-- The Hilbert space `L²(-πτ, πτ)` of the densities of the functions of `PW_τ`. -/
abbrev PWDensity (τ : ℝ) : Type :=
  Lp ℂ 2 (volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ)))

/-- The function `z ↦ ∫_{-πτ}^{πτ} φ(s) e^{isz} ds` of `PW_τ` with density `φ`. -/
def pwFun (τ : ℝ) (φ : PWDensity τ) : ℂ → ℂ :=
  TauCeti.paleyWienerFunction (Real.pi * τ) φ

theorem pwFun_add (hτ : 0 ≤ τ) (φ ψ : PWDensity τ) : pwFun τ (φ + ψ) = pwFun τ φ + pwFun τ ψ

theorem pwFun_smul (hτ : 0 ≤ τ) (c : ℂ) (φ : PWDensity τ) : pwFun τ (c • φ) = c • pwFun τ φ

/-- The functions with a density in `L²(-πτ, πτ)` belong to `PW_τ`. -/
theorem memPW_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) : MemPW τ (pwFun τ φ)

/-- The **Paley–Wiener theorem**: every function of `PW_τ` has a density. -/
theorem MemPW.exists_density (hτ : 0 ≤ τ) (hf : MemPW τ f) : ∃ φ : PWDensity τ, pwFun τ φ = f

/-- Plancherel's identity. -/
theorem lintegral_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) :
    ∫⁻ x : ℝ, ‖pwFun τ φ x‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi * ‖φ‖ ^ 2)

/-- The pointwise bound of a function of `PW_τ`. -/
theorem norm_pwFun_le (hτ : 0 ≤ τ) (φ : PWDensity τ) (z : ℂ) :
    ‖pwFun τ φ z‖ ≤ √(2 * Real.pi * τ) * ‖φ‖ * Real.exp (Real.pi * τ * |z.im|)
```

* `pwFun_add`, `pwFun_smul`: `TauCeti.paleyWienerTransform` is linear and `paleyWienerTransform_apply` is `rfl`-like; or use `paleyWienerFunction_add/smul` with
  `paleyWienerFunction_congr_ae_restrict` and `Lp.coeFn_add`, `Lp.coeFn_smul`.
* `memPW_pwFun`: entire by `differentiable_paleyWienerFunction`; type by `norm_paleyWienerFunction_le_sqrt`; `L²` by `memLp_paleyWienerFunction` with `Lp.memLp φ`.
* `MemPW.exists_density`: `exists_paleyWienerFunction_of_exp_type` with `t = πτ`. Its growth hypothesis is `∀ ε > 0, ∃ B, ∀ z, ‖F z‖ ≤ B exp((t+ε)‖z‖)`: from
  `|f(z)| ≤ C e^{t|Im z|}` take `B = max C 0` and `|Im z| ≤ ‖z‖`. It gives `φ` with `MemLp φ 2`; take `φ.toLp` and `paleyWienerFunction_congr_ae_restrict`.
* `lintegral_pwFun`: `integral_norm_paleyWienerFunction_sq` (Bochner) and `Lp.integral_norm_sq_eq_norm_sq`; pass to `∫⁻` with `ofReal_integral_eq_lintegral_ofReal`
  (integrable since `MemLp 2`), `‖x‖ₑ² = ofReal(‖x‖²)`.
* `norm_pwFun_le`: `norm_paleyWienerFunction_le_sqrt`: `√(2t) √(∫|φ|²)`, `2t = 2πτ`.

## 2. Evaluations and the lattice basis
```lean
/-- The density `s ↦ e^{-isx}` on `(-πτ, πτ)`, which represents the evaluation at `x ∈ ℝ`. -/
def evalVec (τ x : ℝ) : PWDensity τ :=
  MemLp.toLp (fun s : ℝ ↦ exp (-(I * s * x)))
    (MemLp.of_bound (by fun_prop) 1 (.of_forall fun s ↦ by simp [norm_exp]))

theorem inner_evalVec (hτ : 0 ≤ τ) (x : ℝ) (φ : PWDensity τ) :
    ⟪evalVec τ x, φ⟫_ℂ = pwFun τ φ x

theorem norm_evalVec_sq (hτ : 0 ≤ τ) (x : ℝ) : ‖evalVec τ x‖ ^ 2 = 2 * Real.pi * τ

/-- The normalized evaluations at the points of the lattice `ℤ / τ` form a Hilbert basis. -/
theorem exists_latticeBasis (hτ : 0 < τ) :
    ∃ e : HilbertBasis ℤ ℂ (PWDensity τ),
      ∀ k : ℤ, e k = ((√(2 * Real.pi * τ))⁻¹ : ℂ) • evalVec τ (k / τ)
```

* `inner_evalVec`: `⟪k, φ⟫ = ∫_I conj(k) φ` (`MeasureTheory.L2.inner_def`), `conj(e^{-isx}) = e^{isx}`; replace the representative of `evalVec` a.e. by `MemLp.coeFn_toLp`; the
  integral over `Ioc` is the interval integral (`intervalIntegral.integral_of_le`).
* `norm_evalVec_sq`: `|e^{-isx}| = 1`, the measure of `I` is `2πτ`.
* `exists_latticeBasis`: put `T = 2πτ > 0`. The vectors `(2πτ)^{-1/2} e^{-isk/τ}`, `k ∈ ℤ`, on `(-T/2, T/2]`. *Orthonormal*: `∫_{-πτ}^{πτ} e^{i s (j-k)/τ} ds = 0` for `j ≠ k`
  (`integral_exp_mul_complex`; `e^{iπ(j-k)} = e^{-iπ(j-k)}`), `= 2πτ` for `j = k`. *Complete*: if `φ ⟂` all of them, all Fourier coefficients of `φ` on the interval vanish;
  by `hasSum_sq_fourierCoeffOn` (Parseval on `[a, b]`, with `a = -πτ`, `b = πτ`, `b - a = T`; here `fourierCoeffOn hab φ n = (1/T) ∫_a^b e^{-2πi n s/T} φ(s) ds` and
  `2πn/T = n/τ`) `∫|φ|² = 0`, so `φ = 0`. Then `HilbertBasis.mkOfOrthogonalEqBot` and `HilbertBasis.coe_mkOfOrthogonalEqBot`.
  (`fourierCoeffOn` has the sign `e^{-ins/τ}` and `⟪e_k, φ⟫` has `e^{+isk/τ}`: use `n = -k`.)

## 3. Operations
```lean
theorem MemPW.mono (hf : MemPW τ f) (h : τ ≤ d) : MemPW d f

theorem MemPW.add (hf : MemPW τ f) (hg : MemPW τ g) : MemPW τ (f + g)

theorem MemPW.const_smul (hf : MemPW τ f) (c : ℂ) : MemPW τ (c • f)

theorem MemPW.comp_add_const (hf : MemPW τ f) (x : ℝ) : MemPW τ fun z ↦ f (z + x)

/-- The Parseval identity on the lattice `ℤ / d`, `d ≥ τ`: `∑ |f(k/d)|² = d ∫ |f|²`. -/
theorem MemPW.tsum_lattice (hf : MemPW τ f) (hd : 0 < d) (h : τ ≤ d) :
    ∑' k : ℤ, ‖f ((k / d : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal d * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2
```

* `mono`: `e^{πτ|y|} ≤ e^{πd|y|}`; replace `C` by `max C 0` (or note `C ≥ ‖f 0‖ ≥ 0`). `add`, `const_smul`: triangle inequality, `MemLp.add`, `MemLp.const_smul`.
* `comp_add_const`: `Im(z + x) = Im z`; `L²` by translation invariance (`MemLp.comp_measurePreserving` with `measurePreserving_add_right`).
* `tsum_lattice`: `f ∈ PW_d` by `mono`; `f = pwFun d φ`; with the basis `e` of `exists_latticeBasis` for `d`, `f(k/d) = ⟪evalVec d (k/d), φ⟫ = √(2πd) ⟪e k, φ⟫`, so
  `∑|f(k/d)|² = 2πd ∑|⟪e k, φ⟫|² = 2πd ‖φ‖²` (`HilbertBasis.tsum_inner_mul_inner` / `HilbertBasis.hasSum_repr` / Parseval) `= d ∫|f|²`.

## 4. Two estimates
```lean
/-- The bound of an entire function of exponential type by its supremum on the real line
(Phragmén–Lindelöf). -/
theorem norm_le_of_forall_real_le {t C M : ℝ} (ht : 0 ≤ t) (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (t * |z.im|)) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * Real.exp (t * |z.im|)

/-- For a separated sequence, `∑ |f(a)|² ≤ C ∫ |f|²` on `PW_τ`. -/
theorem exists_tsum_le_lintegral (hτ : 0 ≤ τ) (hΛ : IsSeparatedReal Λ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f →
      ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2
```

* `norm_le_of_forall_real_le`. Upper half-plane: `h(z) = f(z) e^{itz}` satisfies `|h(z)| = |f(z)| e^{-t y} ≤ C` for `y ≥ 0` and `|h(x)| ≤ M`. Apply
  `PhragmenLindelof.right_half_plane_of_bounded_on_real` (rotate: `w ↦ h(i w)`, `Re w > 0`; boundary `Re w = 0` is the real line): hypotheses: `DiffContOnCl`; growth
  `O(exp(B|w|^c))`, `c < 2` (bounded, take `c = 1`, `B = 0`); bounded on the positive real axis (by `C`); `‖·‖ ≤ M` on the imaginary axis. Conclusion `|h| ≤ M`. So
  `|f(z)| ≤ M e^{ty}`. Lower half-plane: apply this to `z ↦ f(-z)`, or to `conj (f (conj z))`.
* `exists_tsum_le_lintegral`. Let `δ` be the separation of `Λ`; we may take `δ ≤ 1`, `s = δ/2`. For `a ∈ Λ` the mean value bound (the disc average of `|f|²`; Tau Ceti
  `norm_rpow_le_setAverage_ball` in `Complex.JensenFormula` with exponent `2`, or Cauchy–Schwarz in `MeanValue`) gives `|f(a)|² ≤ (1/πs²) ∫_{D(a,s)} |f|²`. The discs `D(a, s)` are
  disjoint and lie in `{|Im z| < s}`, so `∑|f(a)|² ≤ (1/πs²) ∫_{|y|<s} ∫_ℝ |f(x+iy)|² dx dy`. For fixed `y`, `f(x + iy)` has density `φ(s) e^{-sy}`, of norm
  `≤ e^{t|y|}‖φ‖`, so the inner integral is at most `e^{2t|y|} ∫|f|²`. Total: `C = (2s/πs²) e^{2ts}`. (`pwFun(φ)(x + iy) = paleyWienerFunction t (φ e^{-·y}) x`; then
  `integral_norm_paleyWienerFunction_sq`. Measure on `ℂ`: `Complex.volume_preserving_equiv_real_prod`, Tonelli.)
  *Alternative without area integrals*, simpler: `|f(a)|² ≤ (2/δ)∫_{a-δ/2}^{a+δ/2}(|f|² + ...)`. For `x` in `J_a = (a-δ/2, a+δ/2)`, `|f(a)| ≤ |f(x)| + ∫_{J_a}|f'|`, so
  `|f(a)|² ≤ (2/δ)∫_{J_a}|f|² + 2δ∫_{J_a}|f'|²`; the `J_a` are disjoint and `∫|f'|² ≤ t² ∫|f|²` because `f'` has density `isφ(s)`. Then `C = 2/δ + 2δt²`. Either is accepted.

## 5. Uniqueness sets
```lean
/-- Moving a zero (p. 68): if `f ∈ PW_τ` and `f(α) = 0`, then `f(z) (z - β)/(z - α)` belongs to
`PW_τ` and vanishes at `β`. -/
theorem MemPW.exists_replace_zero (hf : MemPW τ f) {α : ℂ} (hα : f α = 0) (β : ℂ) :
    ∃ g : ℂ → ℂ, MemPW τ g ∧ g β = 0 ∧ ∀ z, z ≠ α → g z = f z * ((z - β) / (z - α))

/-- A finite number of points of `Λ` can be moved without changing the uniqueness problem (p. 68).
-/
theorem isUniquenessPW_union_iff {F G : Finset ℝ} (hFG : F.card = G.card)
    (hF : Disjoint Λ F) (hG : Disjoint Λ G) :
    IsUniquenessPW τ (Λ ∪ F) ↔ IsUniquenessPW τ (Λ ∪ G)

/-- A set with a finite accumulation point is a uniqueness set (p. 68). -/
theorem isUniquenessPW_of_accPt {x : ℝ} (h : AccPt x (𝓟 Λ)) : IsUniquenessPW τ Λ

/-- A finite set is not a uniqueness set (p. 68). -/
theorem not_isUniquenessPW_of_finite (hτ : 0 < τ) (hΛ : Λ.Finite) : ¬ IsUniquenessPW τ Λ
```

* `exists_replace_zero`: `g(z) = (z - β) · dslope f α z`. `dslope f α` is entire (`Differentiable.dslope`-type lemma: `(differentiableOn_dslope …)`), equals `f(z)/(z - α)` for `z ≠ α`.
  *Growth*: for `|z - α| ≥ 1`, `|(z-β)/(z-α)| ≤ 1 + |α-β|`. For `|z - α| < 1`, `g` is bounded by continuity on the closed disc, and `e^{πτ|y|}` is bounded below there by a positive
  constant (for any sign of `τ`). *L²*: `g` is continuous, hence square integrable on `|x - α| ≤ 1`; outside it is at most `(1+|α-β|)|f|`: use `MemLp` of an indicator sum, or
  `MemLp.mono'`-type domination by `(1+|α-β|)‖f x‖ + K·1_{[Re α - 1, Re α + 1]}(x)`.
* `isUniquenessPW_union_iff`. By symmetry prove: if `Λ ∪ F` is *not* a uniqueness set, neither is `Λ ∪ G`. Replacing `F, G` by `F \ G`, `G \ F` and `Λ` by `Λ ∪ (F ∩ G)` we may assume
  `F ∩ G = ∅` (cardinals remain equal: `Finset.card_sdiff_add_card_inter`). Let `f ≠ 0` vanish on `Λ ∪ F`. Induction on `F`: with a bijection `F ≃ G`, replace one zero `α ∈ F` by the
  corresponding `β ∈ G`. The new `g` is not `0` (its values off `α, β` are nonzero multiples of those of `f`; a nonzero entire function is nonzero off a countable set, or: if `g = 0`
  then `f = 0` off `{α, β}` and by continuity everywhere); `g` vanishes at `β` and at every zero of `f` other than `α`. Convenient induction statement: for all `n`, `Λ`, disjoint `F, G` of
  cardinal `n` disjoint from `Λ`; the step takes `Λ' = Λ ∪ {β}`.
* `isUniquenessPW_of_accPt`: `f` is analytic on `ℂ`, vanishes on `Λ` seen in `ℂ`, which accumulates at `x`: `AnalyticOnNhd.eq_of_frequently_eq`
  (`AccPt x (𝓟 Λ)` ⟹ `∃ᶠ y in 𝓝[≠] x, y ∈ Λ`, `accPt_iff_frequently`; map by the injective continuous `ofReal`).
* `not_isUniquenessPW_of_finite`: `s(z) = sin(πτz)/(πτz)` (value `1` at `0`; as `dslope` or as the function with constant density) belongs to `PW_τ`, is not zero, and vanishes at `k/τ`,
  `k ∈ ℤ\{0}`. Choose `G ⊂ {k/τ : k ≥ 1}` with `#G = #Λ` and `G ∩ Λ = ∅`. `∅ ∪ G` is not a uniqueness set, so neither is `∅ ∪ Λ` by `isUniquenessPW_union_iff`.

# M01 — The Paley–Wiener space (`PaleyWiener.lean`)

**Paper**: pp. 68–69. **Depends on**: `Defs`; Tau Ceti `Analysis.Fourier.PaleyWiener` and `.Converse`, `Analysis.Complex.PhragmenLindelof.Basic`, `Analysis.Complex.JensenFormula` (namespace `TauCeti`; `PaleyWiener/Multiplication` and `PaleyWiener/MeasureUniqueness` are not compiled: do not import them); Mathlib `Analysis.Fourier.AddCircle`,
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

/-- The function `sin (πτz) / (πτz)` of `PW_τ`: it is `1` at `0` and vanishes on `ℤ / τ \ {0}`. -/
theorem exists_sinc (hτ : 0 < τ) :
    ∃ s : ℂ → ℂ, MemPW τ s ∧ s 0 = 1 ∧ ∀ k : ℤ, k ≠ 0 → s ((k / τ : ℝ) : ℂ) = 0 := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  have he : pwFun τ (evalVec τ 0) = TauCeti.paleyWienerFunction (Real.pi * τ) 1 := by
    refine TauCeti.paleyWienerFunction_congr_ae_restrict ht ?_
    filter_upwards [MemLp.coeFn_toLp (μ := volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ)))
      (f := fun s : ℝ ↦ exp (-(I * s * (0 : ℝ)))) (p := 2)
      (MemLp.of_bound (by fun_prop) 1 (.of_forall fun s ↦ by simp))] with s hs
    exact hs.trans (by simp)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  refine ⟨((2 * Real.pi * τ : ℂ)⁻¹) • pwFun τ (evalVec τ 0),
    (memPW_pwFun hτ.le _).const_smul _, ?_, fun k hk ↦ ?_⟩
  · rw [he, Pi.smul_apply, TauCeti.paleyWienerFunction_def]
    simp only [Pi.one_apply, mul_zero, Complex.exp_zero, mul_one,
      intervalIntegral.integral_const, smul_eq_mul, real_smul]
    push_cast
    field_simp
    ring
  · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hz : ((k / τ : ℝ) : ℂ) ≠ 0 := by push_cast; exact div_ne_zero hk' hτ'
    rw [he, Pi.smul_apply, TauCeti.paleyWienerFunction_one _ hz]
    have : ((Real.pi * τ : ℝ) : ℂ) * ((k / τ : ℝ) : ℂ) = k * Real.pi := by
      push_cast; field_simp
    rw [this, Complex.sin_int_mul_pi]; simp

/-- The Parseval identity on the lattice `ℤ / d`, `d ≥ τ`: `∑ |f(k/d)|² = d ∫ |f|²`. -/
theorem MemPW.tsum_lattice (hf : MemPW τ f) (hd : 0 < d) (h : τ ≤ d) :
    ∑' k : ℤ, ‖f ((k / d : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal d * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2
```

* `mono`: `e^{πτ|y|} ≤ e^{πd|y|}`; replace `C` by `max C 0` (or note `C ≥ ‖f 0‖ ≥ 0`). `add`, `const_smul`: triangle inequality, `MemLp.add`, `MemLp.const_smul`.
* `comp_add_const`: `Im(z + x) = Im z`; `L²` by translation invariance (`MemLp.comp_measurePreserving` with `measurePreserving_add_right`).
* `exists_sinc`: already proved in the file (rv1), given `memPW_pwFun` and `const_smul`.
* `tsum_lattice`: `f ∈ PW_d` by `mono`; `f = pwFun d φ`; with the basis `e` of `exists_latticeBasis` for `d`, `f(k/d) = ⟪evalVec d (k/d), φ⟫ = √(2πd) ⟪e k, φ⟫`, so
  `∑|f(k/d)|² = 2πd ∑|⟪e k, φ⟫|² = 2πd ‖φ‖²` (`HilbertBasis.tsum_inner_mul_inner`, `HilbertBasis.hasSum_inner_mul_inner`) `= d ∫|f|²`.

## 4. Two estimates
```lean
/-- The bound of an entire function of exponential type by its supremum on the real line
(Phragmén–Lindelöf). -/
theorem norm_le_of_forall_real_le {t C M : ℝ} (ht : 0 ≤ t) (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (t * |z.im|)) (hM : ∀ x : ℝ, ‖f x‖ ≤ M) (z : ℂ) :
    ‖f z‖ ≤ M * Real.exp (t * |z.im|) := by
  have h0 : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hC 0); simpa using h
  refine TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp hf
    (fun ε hε ↦ ⟨C, fun w ↦ (hC w).trans ?_⟩) hM z
  have := abs_im_le_norm w
  gcongr
  linarith

/-- The values of `f ∈ PW_τ` are controlled by the integrals of one function `W` near the points. -/
theorem exists_local_majorant (hτ : 0 ≤ τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f → ∃ W : ℝ → ℝ≥0∞, Measurable W ∧
      ∫⁻ y, W y ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∧
      ∀ a : ℝ, ‖f a‖ₑ ^ 2 ≤ ∫⁻ y in Ioo (a - δ) (a + δ), W y

/-- For a separated sequence, `∑ |f(a)|² ≤ C ∫ |f|²` on `PW_τ`. -/
theorem exists_tsum_le_lintegral (hτ : 0 ≤ τ) (hΛ : IsSeparatedReal Λ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f →
      ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2
```

* `norm_le_of_forall_real_le`: already proved in the file (rv1), by `TauCeti.PhragmenLindelof.norm_le_mul_exp_abs_im_of_forall_pos_norm_le_exp`.
* `exists_local_majorant`. `W(y) = (πδ²)⁻¹ ∫_{|v|<δ} |f(y + iv)|² dv`. Measurable: `Measurable.lintegral_prod_right'`, since `(y,v) ↦ f(y+iv)` is continuous. `D(a,δ) ⊆ (a-δ,a+δ) × (-δ,δ)`, so
`AnalyticOnNhd.norm_rpow_le_setAverage_ball` with `p = 2` and Tonelli give `|f(a)|² ≤ (πδ²)⁻¹∫_{D(a,δ)}|f|² ≤ ∫_{a-δ}^{a+δ} W`. With `t = πτ`, `x ↦ f(x + iv)` has density `φ(s)e^{-sv}`, so
`∫|f(x+iv)|²dx ≤ e^{2t|v|}∫|f|²`, and `∫W ≤ (πδ²)⁻¹ · 2δ e^{2tδ} ∫|f|²`. (The variant with `f'` also works, with `W = δ⁻¹|f|² + 4δ|f'|²` and `C = δ⁻¹ + 4δt²`, but no compiled Tau Ceti lemma
gives the derivative of `paleyWienerFunction`; the disc version needs no derivative.)
* *`exists_tsum_le_lintegral`*: let `δ₀` be the separation and `δ = δ₀/2`; the intervals `(a-δ, a+δ)`, `a ∈ Λ`, are disjoint, so every finite partial sum is `≤ ∫W ≤ C∫|f|²`.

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
* `not_isUniquenessPW_of_finite`: the function `s` of `exists_sinc` belongs to `PW_τ`, is not zero, and vanishes at `k/τ`, `k ∈ ℤ\{0}`. Choose `G ⊂ {k/τ : k ≥ 1}` with `#G = #Λ` and `G ∩ Λ = ∅`. `∅ ∪ G` is not a uniqueness set, so neither is `∅ ∪ Λ` by `isUniquenessPW_union_iff`.

## Implementation notes
* The elementary facts on separated sets (finitely many points in bounded intervals, countability, disjoint intervals around the points, adding a point) are in `Separated.lean`; the mean value bound `enorm_sq_le_setLIntegral_ball` used by `exists_local_majorant` is in `Holomorphic.lean`.
* `pwFun_evalVec` gives the function with density `evalVec τ x` explicitly: `2 sin(πτ(z - x))/(z - x)`. It is used for `exists_sinc` and again in M06; `norm_inner_smul_evalVec` relates the coefficients in the lattice basis to values, in M06 and M08.
* `isUniquenessPW_union_iff` moves the zeros one at a time, by induction, after removing the common points. The uniqueness set with an accumulation point uses Tau Ceti's `DifferentiableOn.eqOn_of_frequently_ofReal_eq`.
* The Paley–Wiener theorem is not imported from Tau Ceti's `Analysis.Fourier.PaleyWiener.Converse` but from `PaleyWienerConverse.lean`, an adapted copy of its proof. The step that differs is the shift of the line of
  integration, `integral_horizontal_eq`: for `G` entire with `|G(x+iy)| ≤ C e^{ky}/(1+x²)`, `y ≤ 0`, Cauchy's theorem (Mathlib) on the rectangle with vertices `±T + iy`, `±T` gives
  `∫_{-T}^T G(x+iy)dx - ∫_{-T}^T G(x)dx + i∫_y^0 G(T+is)ds - i∫_y^0 G(-T+is)ds = 0`, and the vertical integrals are at most `C|y|/(1+T²)`. Tau Ceti uses the residue theorem for cycles, whose lemma
  `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` did not finish the kernel check of `lake comparator` within 18 GB.

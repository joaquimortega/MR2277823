/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import HarmonicMeasureDensities.HarmonicDensity
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Interpolation in the Bergman space (M09)

The necessary condition `D⁺_S(Λ) ≤ τ` of Theorem 2.4, from the open mapping theorem and Jensen's
formula. With Theorem 3.2 it gives `D⁺_h(Λ) ≤ τ`.

## Implementation notes

* `exists_dual_of_isInterpolatingBergman` uses Baire's theorem on `ℓ²(Λ)`: the sets of the data
  solved by a function of norm at most `n` are closed (Montel and Fatou). The difference of the two
  solutions for the centre of a ball and for a point near it replaces convexity and symmetry.
* In Jensen's formula no monotonicity of the circle means is used: polar coordinates give a radius
  `r ∈ (s, (1 + s) / 2)` with a small mean. The mean is bounded by a constant `L ≥ e`, so that
  Jensen's inequality for `log` holds at the zeros too.
* The second statement uses only the inequality `D⁺_h ≤ D⁺_S`
  (`HMD.upperHarmonicDensity_le_upperDensity`).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {τ : ℝ}

/-- A lower bound for `y ^ e` when `y` is comparable to `x`, for a real exponent `e` of any sign. -/
private theorem min_rpow_mul_le_rpow {a b x y : ℝ} (e : ℝ) (ha : 0 < a) (hx : 0 < x)
    (h1 : a * x ≤ y) (h2 : y ≤ b * x) : min (a ^ e) (b ^ e) * x ^ e ≤ y ^ e := by
  have hy : 0 < y := (mul_pos ha hx).trans_le h1
  have hab : a ≤ b := le_of_mul_le_mul_right (h1.trans h2) hx
  have hb : 0 < b := ha.trans_le hab
  rcases le_total 0 e with he | he
  · calc min (a ^ e) (b ^ e) * x ^ e ≤ a ^ e * x ^ e := by gcongr; exact min_le_left _ _
      _ = (a * x) ^ e := (Real.mul_rpow ha.le hx.le).symm
      _ ≤ y ^ e := Real.rpow_le_rpow (mul_pos ha hx).le h1 he
  · calc min (a ^ e) (b ^ e) * x ^ e ≤ b ^ e * x ^ e := by gcongr; exact min_le_right _ _
      _ = (b * x) ^ e := (Real.mul_rpow hb.le hx.le).symm
      _ ≤ y ^ e := Real.rpow_le_rpow_of_nonpos hy h2 he

/-- The mean value bound on the disk `D(z, (1 - |z|)/2)`, with the weight of `B_τ`. -/
theorem exists_enorm_sq_le_setLIntegral (τ : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤
        C * ∫⁻ w in ball z ((1 - ‖z‖) / 2),
          ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 1)) := by
  set e : ℝ := 2 * τ - 1 with he
  set c : ℝ := min ((1 / 2 : ℝ) ^ e) ((3 / 2 : ℝ) ^ e)
  have hc0 : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  have hK : 0 < 4 / (Real.pi * c) := div_pos four_pos (mul_pos Real.pi_pos hc0)
  refine ⟨(4 / (Real.pi * c)).toNNReal, Real.toNNReal_pos.2 hK, fun f hf z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set δ : ℝ := 1 - ‖z‖
  have hδ0 : 0 < δ := sub_pos.2 hz1
  have hnorm : ∀ w ∈ closedBall z (δ / 2), δ / 2 ≤ 1 - ‖w‖ ∧ 1 - ‖w‖ ≤ 3 / 2 * δ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w z
    have h2 := norm_le_norm_add_norm_sub w z
    exact ⟨by linarith, by linarith⟩
  have hsub : closedBall z (δ / 2) ⊆ 𝔻 := fun w hw ↦
    mem_ball_zero_iff.2 (by linarith [(hnorm w hw).1])
  have han : AnalyticOnNhd ℂ f (closedBall z (δ / 2)) := (hf.analyticOnNhd isOpen_ball).mono hsub
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z (δ / 2)) :=
    ((han.continuousOn.norm.pow 2).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  set J : ℝ := ∫ w in ball z (δ / 2), ‖f w‖ ^ 2 with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
  have hvol : volume.real (ball z (δ / 2)) = Real.pi * (δ / 2) ^ 2 := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  have hmean : ‖f z‖ ^ 2 ≤ (Real.pi * (δ / 2) ^ 2)⁻¹ * J := by
    have h := AnalyticOnNhd.norm_rpow_le_setAverage_ball han (half_pos hδ0) zero_le_two
    simp only [Real.rpow_two] at h
    rwa [setAverage_eq, hvol, smul_eq_mul] at h
  have hmain : ‖f z‖ ^ 2 * δ ^ (2 * τ + 1) ≤ 4 / (Real.pi * c) * (J * (c * δ ^ e)) := by
    have hpow : δ ^ (2 * τ + 1) = δ ^ e * δ ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add hδ0, he]
      ring_nf
    calc ‖f z‖ ^ 2 * δ ^ (2 * τ + 1)
        ≤ (Real.pi * (δ / 2) ^ 2)⁻¹ * J * δ ^ (2 * τ + 1) := by gcongr
      _ = 4 / (Real.pi * c) * (J * (c * δ ^ e)) := by
          rw [hpow]
          field_simp
          ring
  have hlow : ENNReal.ofReal (J * (c * δ ^ e)) ≤
      ∫⁻ w in ball z (δ / 2), ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ e) := by
    have hJe : ENNReal.ofReal J = ∫⁻ w in ball z (δ / 2), ‖f w‖ₑ ^ 2 := by
      rw [hJ, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [ENNReal.ofReal_mul hJ0, hJe, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
    have h := hnorm w (ball_subset_closedBall hw)
    gcongr
    exact min_rpow_mul_le_rpow e (by norm_num) hδ0 (by linarith [h.1]) h.2
  calc ‖f z‖ₑ ^ 2 * ENNReal.ofReal (δ ^ (2 * τ + 1))
      = ENNReal.ofReal (‖f z‖ ^ 2 * δ ^ (2 * τ + 1)) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (4 / (Real.pi * c) * (J * (c * δ ^ e))) := ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (4 / (Real.pi * c)) * ENNReal.ofReal (J * (c * δ ^ e)) :=
        ENNReal.ofReal_mul hK.le
    _ ≤ _ := by
        rw [ENNReal.ofNNReal_toNNReal]
        gcongr

/-- The mean value bound: `|f(z)|² ≤ C (1 - |z|)^{-(2τ+1)} ‖f‖²` in `B_τ`. -/
theorem exists_enorm_sq_le_bergman (τ : ℝ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤ C * bergmanNormSq τ f := by
  obtain ⟨C, -, hC⟩ := exists_enorm_sq_le_setLIntegral τ
  refine ⟨C, fun f hf z hz ↦ (hC f hf z hz).trans ?_⟩
  gcongr
  refine lintegral_mono_set fun w hw ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [mem_ball, dist_eq_norm] at hw
  have h1 := norm_le_norm_add_norm_sub' w z
  exact mem_ball_zero_iff.2 (by linarith)

/-- A locally uniform limit of holomorphic functions with `‖f‖² ≤ M` in `B_τ` is bounded in the
same way (Montel and Fatou). -/
private theorem exists_subseq_tendsto_bergman {M : ℝ≥0} {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) 𝔻) (hM : ∀ n, bergmanNormSq τ (f n) ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g 𝔻 ∧
      (∀ z ∈ 𝔻, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z))) ∧ bergmanNormSq τ g ≤ M := by
  obtain ⟨C, hC⟩ := exists_enorm_sq_le_bergman τ
  have hbdd : TauCeti.IsLocallyBoundedOn f 𝔻 := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK hKc
    have hcont : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖) ^ (2 * τ + 1)) K :=
      (continuousOn_const.sub continuous_norm.continuousOn).rpow_const fun z hz ↦
        Or.inl (sub_pos.2 (mem_ball_zero_iff.1 (hK hz))).ne'
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ z hz ↦ absurd hz (notMem_empty z)⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hKc.exists_isMinOn hne hcont
    set m : ℝ := (1 - ‖z₀‖) ^ (2 * τ + 1)
    have hm0 : 0 < m := Real.rpow_pos_of_pos (sub_pos.2 (mem_ball_zero_iff.1 (hK hz₀))) _
    refine ⟨Real.sqrt (C * M / m), fun n z hz ↦ Real.le_sqrt_of_sq_le ?_⟩
    have h1 : ‖f n z‖ₑ ^ 2 * ENNReal.ofReal m ≤ C * M :=
      calc ‖f n z‖ₑ ^ 2 * ENNReal.ofReal m
          ≤ ‖f n z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) := by
            gcongr
            exact hmin hz
        _ ≤ C * bergmanNormSq τ (f n) := hC _ (hf n) z (hK hz)
        _ ≤ C * M := by gcongr; exact hM n
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _), NNReal.coe_mul] at h1
    exact (le_div_iff₀ hm0).2 h1
  obtain ⟨φ, g, hφ, hg, hlim⟩ := TauCeti.montel isOpen_ball hf hbdd
  have hpt : ∀ z ∈ 𝔻, Tendsto (fun n ↦ f (φ n) z) atTop (𝓝 (g z)) := fun z hz ↦
    hlim.tendsto_at hz
  refine ⟨φ, g, hφ, hg, hpt, ?_⟩
  set F : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
    ‖f (φ n) z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ - 1))
  have hmeas : ∀ n, AEMeasurable (F n) (volume.restrict 𝔻) := fun n ↦
    (((hf (φ n)).continuousOn.aemeasurable measurableSet_ball).eNorm.pow_const 2).mul
      (by fun_prop)
  calc bergmanNormSq τ g = ∫⁻ z in 𝔻, liminf (fun n ↦ F n z) atTop := by
        refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        refine (Tendsto.liminf_eq ?_).symm
        exact ENNReal.Tendsto.mul_const
          (((ENNReal.continuous_pow 2).tendsto _).comp (hpt z hz).eNorm)
          (Or.inr ENNReal.ofReal_ne_top)
    _ ≤ liminf (fun n ↦ ∫⁻ z in 𝔻, F n z) atTop := lintegral_liminf_le' hmeas
    _ ≤ M := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hM (φ n))

/-- `‖f - g‖² ≤ 2 ‖f‖² + 2 ‖g‖²` in `B_τ`. -/
private theorem bergmanNormSq_sub_le {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f 𝔻) :
    bergmanNormSq τ (fun z ↦ f z - g z) ≤ 2 * bergmanNormSq τ f + 2 * bergmanNormSq τ g := by
  have hmeas : AEMeasurable (fun z ↦ 2 * (‖f z‖ₑ ^ 2 *
      ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ - 1)))) (volume.restrict 𝔻) :=
    (((hf.continuousOn.aemeasurable measurableSet_ball).eNorm.pow_const 2).mul
      (by fun_prop)).const_mul 2
  unfold bergmanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' hmeas]
  refine lintegral_mono fun z ↦ ?_
  have h : ‖f z - g z‖ₑ ^ 2 ≤ 2 * ‖f z‖ₑ ^ 2 + 2 * ‖g z‖ₑ ^ 2 := by
    have h2 : ‖f z - g z‖ ^ 2 ≤ 2 * ‖f z‖ ^ 2 + 2 * ‖g z‖ ^ 2 := by
      nlinarith [norm_sub_le (f z) (g z), norm_nonneg (f z - g z),
        sq_nonneg (‖f z‖ - ‖g z‖)]
    have h3 := ENNReal.ofReal_le_ofReal h2
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat] at h3
  refine (mul_le_mul_left h _).trans_eq ?_
  ring

/-- If `Λ` is interpolating for `B_τ`, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions
with `‖f‖² ≤ C (1 - |b|)^{2τ+1}` (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingBergman (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ f : ℂ → ℂ, MemBergman τ f ∧ f b = 1 ∧
      (∀ a ∈ Λ, a ≠ b → f a = 0) ∧
      bergmanNormSq τ f ≤ ENNReal.ofReal (C * (1 - ‖b‖) ^ (2 * τ + 1)) := by
  classical
  set w : ℂ → ℝ := fun a ↦ Real.sqrt ((1 - ‖a‖) ^ (2 * τ + 1))
  have hpos : ∀ a ∈ Λ, 0 < 1 - ‖a‖ := fun a ha ↦ sub_pos.2 (mem_ball_zero_iff.1 (hΛ ha))
  have hw0 : ∀ a ∈ Λ, 0 < w a := fun a ha ↦
    Real.sqrt_pos.2 (Real.rpow_pos_of_pos (hpos a ha) _)
  have hw2 : ∀ a ∈ Λ, w a ^ 2 = (1 - ‖a‖) ^ (2 * τ + 1) := fun a ha ↦
    Real.sq_sqrt (Real.rpow_nonneg (hpos a ha).le _)
  let Y := lp (fun _ : Λ ↦ ℂ) 2
  let S : ℕ → Set Y := fun n ↦ {u | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 ∧
    bergmanNormSq τ f ≤ (n : ℝ≥0) ∧ ∀ a : Λ, f a * (w a : ℂ) = u a}
  have heval : ∀ a : Λ, Continuous fun u : Y ↦ u a := fun a ↦
    (continuous_apply a).comp (lp.uniformContinuous_coe (p := 2)).continuous
  have hclosed : ∀ n, IsClosed (S n) := by
    intro n
    refine isSeqClosed_iff_isClosed.1 fun u v hu huv ↦ ?_
    choose f hfd hfn hfu using hu
    obtain ⟨φ, g, hφ, hg, hpt, hgn⟩ := exists_subseq_tendsto_bergman hfd hfn
    refine ⟨g, hg, hgn, fun a ↦ ?_⟩
    have h1 : Tendsto (fun k ↦ f (φ k) a * (w a : ℂ)) atTop (𝓝 (g a * (w a : ℂ))) :=
      (hpt a (hΛ a.property)).mul_const _
    have h2 : Tendsto (fun k ↦ u (φ k) a) atTop (𝓝 (v a)) :=
      ((heval a).tendsto v).comp (huv.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hfu (φ k) a).symm)
  have hunion : ⋃ n, S n = univ := by
    refine eq_univ_of_forall fun u ↦ ?_
    set v : ℂ → ℂ := fun a ↦ if ha : a ∈ Λ then u ⟨a, ha⟩ / (w a : ℂ) else 0 with hv
    have hvw : ∀ a : Λ, v a * (w a : ℂ) = u a := fun a ↦ by
      simp only [hv, dite_eq_left a.property, Subtype.coe_eta]
      exact div_mul_cancel₀ _ (ofReal_ne_zero.2 (hw0 a a.property).ne')
    have hsum : ∑' a : Λ, ‖v a‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖(a : ℂ)‖) ^ (2 * τ + 1)) < ∞ := by
      have hterm : ∀ a : Λ, ‖v a‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖(a : ℂ)‖) ^ (2 * τ + 1)) =
          ENNReal.ofReal (‖u a‖ ^ 2) := fun a ↦ by
        rw [← hvw a, ← hw2 a a.property, norm_mul, norm_real,
          Real.norm_of_nonneg (hw0 a a.property).le,
          mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
      have hs : Summable fun a : Λ ↦ ‖u a‖ ^ 2 := by
        have := (lp.memℓp u).summable (p := 2) (by norm_num)
        simpa using this
      simp only [hterm]
      exact hs.tsum_ofReal_lt_top
    obtain ⟨f, hf, hfv⟩ := h v hsum
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hf.norm_lt_top.ne
    exact mem_iUnion.2 ⟨n, f, hf.differentiableOn, by exact_mod_cast hn.le,
      fun a ↦ by rw [hfv a a.property, hvw a]⟩
  obtain ⟨n, u₀, hu₀⟩ := nonempty_interior_of_iUnion_of_closed hclosed hunion
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior u₀ hu₀
  refine ⟨16 * n / r ^ 2, by positivity, fun b hb ↦ ?_⟩
  set d : Y := lp.single 2 (⟨b, hb⟩ : Λ) ((r / 2 : ℝ) : ℂ) with hd
  have hdn : ‖d‖ = r / 2 := by
    rw [hd, lp.norm_single (by norm_num), norm_real, Real.norm_of_nonneg (half_pos hr).le]
  have h1 : u₀ + d ∈ S n := by
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hdn]
    exact half_lt_self hr
  obtain ⟨f₁, hf₁, hn₁, hu₁⟩ := h1
  obtain ⟨f₀, hf₀, hn₀, hu₀'⟩ := interior_subset hu₀
  set c : ℂ := (w b : ℂ) / ((r / 2 : ℝ) : ℂ) with hc
  have hr2 : ((r / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (half_pos hr).ne'
  have hdiff : ∀ a : Λ, (f₁ a - f₀ a) * (w a : ℂ) = d a := fun a ↦ by
    rw [sub_mul, hu₁ a, hu₀' a, lp.coeFn_add, Pi.add_apply, add_sub_cancel_left]
  have hfd : DifferentiableOn ℂ (fun z ↦ c * (f₁ z - f₀ z)) 𝔻 := (hf₁.sub hf₀).const_mul c
  have hnorm : bergmanNormSq τ (fun z ↦ c * (f₁ z - f₀ z)) ≤
      ENNReal.ofReal (16 * n / r ^ 2 * (1 - ‖b‖) ^ (2 * τ + 1)) := by
    have hc2 : ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hcn : ‖c‖ ^ 2 * (4 * n) = 16 * n / r ^ 2 * (1 - ‖b‖) ^ (2 * τ + 1) := by
      rw [hc, norm_div, norm_real, norm_real, Real.norm_of_nonneg (hw0 b hb).le,
        Real.norm_of_nonneg (half_pos hr).le, div_pow, hw2 b hb]
      field_simp
      ring
    have hmul : bergmanNormSq τ (fun z ↦ c * (f₁ z - f₀ z)) =
        ‖c‖ₑ ^ 2 * bergmanNormSq τ (fun z ↦ f₁ z - f₀ z) := by
      unfold bergmanNormSq
      rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
      simp only [eNorm_mul, mul_pow, mul_assoc]
    have h4 : bergmanNormSq τ (fun z ↦ f₁ z - f₀ z) ≤ ENNReal.ofReal (4 * n) := by
      refine (bergmanNormSq_sub_le hf₁).trans ?_
      refine (add_le_add (mul_le_mul_right hn₁ 2) (mul_le_mul_right hn₀ 2)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
        ENNReal.coe_natCast]
      ring
    rw [hmul, ← hcn, ENNReal.ofReal_mul (sq_nonneg _), ← hc2]
    exact mul_le_mul_right h4 _
  refine ⟨_, ⟨hfd, hnorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_, fun a ha hab ↦ ?_, hnorm⟩
  · have h2 := hdiff ⟨b, hb⟩
    rw [hd, lp.single_apply_self] at h2
    rw [hc, div_mul_eq_mul_div, mul_comm, h2, div_self hr2]
  · have h2 := hdiff ⟨a, ha⟩
    rw [hd, lp.single_apply_ne _ _ _ (fun h ↦ hab (congrArg Subtype.val h))] at h2
    have h3 := (mul_eq_zero.1 h2).resolve_right (ofReal_ne_zero.2 (hw0 a ha).ne')
    simp only [h3, mul_zero]

/-- The change of variables `z = mob b w`: the norm of `f ∘ mob b`, with the weight
`(1 - |w|²)^{2τ-1}`, is controlled by the norm of `f` and `(1 - |b|)^{-(2τ+1)}`. -/
private theorem exists_lintegral_comp_mob_le (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℂ → ℂ, ∀ b ∈ 𝔻,
      ENNReal.ofReal ((1 - ‖b‖) ^ (2 * τ + 1)) *
        (∫⁻ w in 𝔻, ‖f (HMD.mob b w)‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (2 * τ - 1))) ≤
      ENNReal.ofReal K * bergmanNormSq τ f := by
  set e : ℝ := 2 * τ - 1 with he
  set c : ℝ := min ((1 / 2 : ℝ) ^ e) ((1 : ℝ) ^ e)
  have hc0 : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos one_pos _)
  have h4 : (0 : ℝ) < 4 ^ (2 * τ + 1) := Real.rpow_pos_of_pos four_pos _
  refine ⟨4 ^ (2 * τ + 1) / c, div_pos h4 hc0, fun f b hb ↦ ?_⟩
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  set m : ℝ := (1 - ‖b‖) / 4 with hm
  have hm0 : 0 < m := div_pos (sub_pos.2 hb1) four_pos
  set f' : ℂ → ℂ →L[ℝ] ℂ := fun w ↦ (ContinuousLinearMap.toSpanSingleton ℂ
    (-(1 - conj b * b) / (1 - conj b * w) ^ 2)).restrictScalars ℝ
  have hderiv : ∀ w ∈ 𝔻, HasFDerivWithinAt (HMD.mob b) (f' w) 𝔻 w := by
    intro w hw
    have hne := HMD.one_sub_conj_mul_ne_zero hb (ball_subset_closedBall hw)
    have h1 : HasDerivAt (fun z : ℂ ↦ (b - z) / (1 - conj b * z))
        (-(1 - conj b * b) / (1 - conj b * w) ^ 2) w := by
      have hn : HasDerivAt (fun z : ℂ ↦ b - z) (-1) w := (hasDerivAt_id w).const_sub b
      have hd : HasDerivAt (fun z : ℂ ↦ 1 - conj b * z) (-conj b) w := by
        simpa using ((hasDerivAt_id w).const_mul (conj b)).const_sub 1
      exact (hn.div hd hne).congr_deriv (by ring)
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have himg : HMD.mob b '' 𝔻 = 𝔻 := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw ↦ HMD.mob_mem hb hw) fun w hw ↦ ?_
    exact ⟨HMD.mob b w, HMD.mob_mem hb hw, HMD.mob_mob hb (ball_subset_closedBall hw)⟩
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hderiv
    (HMD.mob_injOn hb) (fun z ↦ ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ e))
  rw [himg] at hcv
  have hpt : ∀ w ∈ 𝔻, ENNReal.ofReal (c * m ^ (2 * τ + 1)) *
      (‖f (HMD.mob b w)‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ e)) ≤
      ENNReal.ofReal |(f' w).det| *
        (‖f (HMD.mob b w)‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖HMD.mob b w‖) ^ e)) := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    set D : ℝ := ‖1 - conj b * w‖
    have hD0 : 0 < D :=
      norm_pos_iff.2 (HMD.one_sub_conj_mul_ne_zero hb (ball_subset_closedBall hw))
    have hD2 : D ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_conj]
      nlinarith [norm_nonneg b, norm_nonneg w]
    have hbb : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
    have hww : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set k : ℝ := (1 - ‖b‖ ^ 2) / D ^ 2 with hk
    have hk0 : 0 < k := div_pos hbb (pow_pos hD0 _)
    have hmk : m ≤ k := by
      rw [hk, le_div_iff₀ (pow_pos hD0 _), hm]
      have hD4 : D ^ 2 ≤ 4 := by nlinarith
      have h1 : 1 - ‖b‖ ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      nlinarith [mul_le_mul_of_nonneg_left hD4 (sub_pos.2 hb1).le]
    have hdet : (f' w).det = k ^ 2 := by
      have hgen : ∀ z : ℂ,
          ((ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ).det = ‖z‖ ^ 2 := fun z ↦ by
        simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
          Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
      have h1 : (f' w).det = ‖-(1 - conj b * b) / (1 - conj b * w) ^ 2‖ ^ 2 := hgen _
      have h2 : ‖1 - conj b * b‖ = 1 - ‖b‖ ^ 2 := by
        rw [conj_mul', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real,
          Real.norm_of_nonneg hbb.le]
      rw [h1, norm_div, norm_neg, norm_pow, h2]
    set φ : ℝ := ‖HMD.mob b w‖ with hφ
    have hφ1 : φ < 1 := mem_ball_zero_iff.1 (HMD.mob_mem hb hw)
    have hφ0 : 0 ≤ φ := norm_nonneg _
    have hφk : 1 - φ ^ 2 = k * (1 - ‖w‖ ^ 2) := by
      have h := HMD.one_sub_rho_sq hb hw
      rw [← HMD.norm_mob, mul_comm w] at h
      rw [hφ, h, hk]
      ring
    have hx : 0 < k * (1 - ‖w‖ ^ 2) := mul_pos hk0 hww
    have hlow : c * (k * (1 - ‖w‖ ^ 2)) ^ e ≤ (1 - φ) ^ e := by
      refine min_rpow_mul_le_rpow e (by norm_num) hx ?_ ?_
      · nlinarith
      · nlinarith
    have hreal : c * m ^ (2 * τ + 1) * (1 - ‖w‖ ^ 2) ^ e ≤ k ^ 2 * (1 - φ) ^ e := by
      have hpow : k ^ (2 * τ + 1) = k ^ 2 * k ^ e := by
        rw [← Real.rpow_two, ← Real.rpow_add hk0, he]
        ring_nf
      calc c * m ^ (2 * τ + 1) * (1 - ‖w‖ ^ 2) ^ e
          ≤ c * k ^ (2 * τ + 1) * (1 - ‖w‖ ^ 2) ^ e := by
            have := Real.rpow_nonneg hww.le e
            gcongr
        _ = k ^ 2 * (c * (k * (1 - ‖w‖ ^ 2)) ^ e) := by
            rw [hpow, Real.mul_rpow hk0.le hww.le]
            ring
        _ ≤ k ^ 2 * (1 - φ) ^ e := by gcongr
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (mul_nonneg hc0.le (Real.rpow_nonneg hm0.le _)),
      ENNReal.ofReal_mul (sq_nonneg k)] at h
    rw [hdet, abs_of_nonneg (sq_nonneg k), mul_left_comm, mul_left_comm (ENNReal.ofReal (k ^ 2))]
    exact mul_le_mul_right h _
  have hmain : ENNReal.ofReal (c * m ^ (2 * τ + 1)) *
      (∫⁻ w in 𝔻, ‖f (HMD.mob b w)‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ e)) ≤
      bergmanNormSq τ f := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, bergmanNormSq, ← he, hcv]
    exact setLIntegral_mono' measurableSet_ball hpt
  have hsplit : ENNReal.ofReal ((1 - ‖b‖) ^ (2 * τ + 1)) =
      ENNReal.ofReal (4 ^ (2 * τ + 1) / c) * ENNReal.ofReal (c * m ^ (2 * τ + 1)) := by
    rw [← ENNReal.ofReal_mul (div_pos h4 hc0).le]
    congr 1
    rw [hm, Real.div_rpow (sub_pos.2 hb1).le zero_le_four]
    field_simp
  rw [hsplit, mul_assoc]
  exact mul_le_mul_right hmain _

/-- A radius in `(s, (1 + s) / 2)` on which the mean of `|F|²` is at most `(1 - s)^{-2τ}`. -/
private theorem exists_radius (τ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ F : ℂ → ℂ, DifferentiableOn ℂ F 𝔻 →
      (∫⁻ w in 𝔻, ‖F w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (2 * τ - 1))) ≤
        ENNReal.ofReal M →
      ∀ s ∈ Ico (1 / 2 : ℝ) 1, ∃ r ∈ Ioo s ((1 + s) / 2),
        Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r ≤ K * (1 - s) ^ (-(2 * τ)) := by
  set e : ℝ := 2 * τ - 1 with he
  set c : ℝ := min ((1 / 2 : ℝ) ^ e) ((2 : ℝ) ^ e)
  have hc0 : 0 < c := lt_min (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos two_pos _)
  have h2π := Real.two_pi_pos
  refine ⟨4 * (M + 1) / (c * (2 * Real.pi)), by positivity, fun F hF hI s hs ↦ ?_⟩
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  classical
  set R : ℝ := (1 + s) / 2 with hR
  set g : ℂ → ℝ≥0∞ := 𝔻.indicator
    fun w ↦ ‖F w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ e) with hg
  have hgm : Measurable g := by
    have h1 : Measurable (𝔻.indicator fun w ↦ ‖F w‖ₑ) := by
      have := (hF.continuousOn.eNorm).measurable_piecewise (g := fun _ ↦ 0)
        continuousOn_const measurableSet_ball
      exact this
    have h2 : g = fun w ↦ (𝔻.indicator (fun w ↦ ‖F w‖ₑ) w) ^ 2 *
        𝔻.indicator (fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ e)) w := by
      funext w
      by_cases hw : w ∈ 𝔻 <;> simp [hg, hw]
    rw [h2]
    exact (h1.pow_const 2).mul (Measurable.indicator (by fun_prop) measurableSet_ball)
  set T : ℝ → ℝ≥0∞ := fun r ↦
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * g (circleMap 0 r θ)
  have hcm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2) := by
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hgm.comp ?_)
    unfold circleMap
    fun_prop
  have hTm : Measurable T := hcm.lintegral_prod_right'
  have hpolar : ∫⁻ r in Ioo s R, T r ≤ ENNReal.ofReal M := by
    have h1 : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2) =
        ∫⁻ z, g z := by
      rw [← Complex.lintegral_comp_polarCoord_symm g]
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
      have : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
        rw [Complex.polarCoord_symm_apply, circleMap_zero, exp_mul_I, ofReal_cos, ofReal_sin]
      simp only [this, smul_eq_mul]
    have h2 : ∫⁻ p in Ioo s R ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * g (circleMap 0 p.1 p.2) = ∫⁻ r in Ioo s R, T r := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hcm.aemeasurable]
    rw [← h2]
    refine (lintegral_mono_set ?_).trans (h1.le.trans ?_)
    · rw [polarCoord_target]
      exact prod_mono (fun r hr ↦ lt_trans (by linarith [hs.1] : (0 : ℝ) < s) hr.1) Subset.rfl
    · rwa [hg, lintegral_indicator measurableSet_ball]
  have hex : ∃ r ∈ Ioo s R, T r ≤ ENNReal.ofReal (2 * (M + 1) / (1 - s)) := by
    by_contra! hcon
    have h1 : ∫⁻ _ in Ioo s R, ENNReal.ofReal (2 * (M + 1) / (1 - s)) ≤ ∫⁻ r in Ioo s R, T r :=
      setLIntegral_mono hTm fun r hr ↦ (hcon r hr).le
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)] at h1
    have h2 : 2 * (M + 1) / (1 - s) * (R - s) = M + 1 := by
      rw [hR]
      field_simp
      ring
    rw [h2] at h1
    have h3 := (ENNReal.ofReal_le_ofReal_iff hM).1 (h1.trans hpolar)
    linarith
  obtain ⟨r, hr, hTr⟩ := hex
  refine ⟨r, hr, ?_⟩
  have hr12 : 1 / 2 < r := lt_of_le_of_lt hs.1 hr.1
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    have h := hr.2
    rw [hR] at h
    linarith [hs.2]
  have hmem : ∀ θ, circleMap 0 r θ ∈ 𝔻 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    exact hr1
  have hcont : Continuous fun θ ↦ ‖F (circleMap 0 r θ)‖ ^ 2 :=
    (hF.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem).norm.pow 2
  set J : ℝ := ∫ θ in (-Real.pi)..Real.pi, ‖F (circleMap 0 r θ)‖ ^ 2 with hJ
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hπ fun _ _ ↦ sq_nonneg _
  set W : ℝ := c * (1 - s) ^ e with hW
  have hW0 : 0 < W := mul_pos hc0 (Real.rpow_pos_of_pos hs1 _)
  have hweight : W ≤ (1 - r ^ 2) ^ e := by
    have h := hr.2
    rw [hR] at h
    refine min_rpow_mul_le_rpow e (by norm_num) hs1 ?_ ?_
    · nlinarith [hr.1]
    · nlinarith [hr.1]
  have hlow : ENNReal.ofReal (r * W * J) ≤ T r := by
    have hJe : ENNReal.ofReal J =
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖F (circleMap 0 r θ)‖ ^ 2) := by
      rw [hJ, intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [ENNReal.ofReal_mul (mul_nonneg hr0.le hW0.le), hJe,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_
    rw [hg, indicator_of_mem (hmem θ), norm_circleMap_zero, abs_of_pos hr0,
      ENNReal.ofReal_mul hr0.le, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_assoc,
      mul_comm (ENNReal.ofReal W)]
    gcongr
  have hJle : r * W * J ≤ 2 * (M + 1) / (1 - s) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlow.trans hTr)
  have hJle' : J ≤ 4 * (M + 1) / (1 - s) / W := by
    rw [le_div_iff₀ hW0]
    have h1 : 1 / 2 * (W * J) ≤ r * (W * J) :=
      mul_le_mul_of_nonneg_right hr12.le (mul_nonneg hW0.le hJ0)
    have h2 : 4 * (M + 1) / (1 - s) = 2 * (2 * (M + 1) / (1 - s)) := by ring
    nlinarith
  have havg : Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r = (2 * Real.pi)⁻¹ * J := by
    have hper : Function.Periodic (fun θ ↦ ‖F (circleMap 0 r θ)‖ ^ 2) (2 * Real.pi) :=
      fun θ ↦ by simp only [periodic_circleMap 0 r θ]
    have h := hper.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [Real.circleAverage_def, smul_eq_mul, h]
  have hpow : (1 - s) ^ (-(2 * τ)) = ((1 - s) * (1 - s) ^ e)⁻¹ := by
    rw [Real.rpow_neg hs1.le]
    congr 1
    nth_rw 2 [← Real.rpow_one (1 - s)]
    rw [← Real.rpow_add hs1, he]
    ring_nf
  calc Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r
      ≤ (2 * Real.pi)⁻¹ * (4 * (M + 1) / (1 - s) / W) := by
        rw [havg]
        gcongr
    _ = 4 * (M + 1) / (c * (2 * Real.pi)) * (1 - s) ^ (-(2 * τ)) := by
        rw [hpow, hW]
        have := (Real.rpow_pos_of_pos hs1 e).ne'
        field_simp

/-- Jensen's formula and Jensen's inequality on the circle `|z| = r`, for `F 0 = 1`. -/
private theorem sum_log_le_of_circleAverage_le {F : ℂ → ℂ} {r L : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hF : DifferentiableOn ℂ F 𝔻) (hF0 : F 0 = 1) (hL : Real.exp 1 ≤ L)
    (hA : Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r ≤ L) (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, F u = 0 ∧ ‖u‖ ≤ r) :
    ∑ u ∈ Z, Real.log (r / ‖u‖) ≤ Real.log L / 2 := by
  classical
  have hab : |r| = r := abs_of_pos hr
  have hsub : closedBall (0 : ℂ) r ⊆ 𝔻 := closedBall_subset_ball hr1
  have han : AnalyticOnNhd ℂ F (closedBall 0 |r|) := by
    rw [hab]
    exact (hF.analyticOnNhd isOpen_ball).mono hsub
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) |r| := mem_closedBall_self (abs_nonneg _)
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlogL : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 hL
  have hF00 : F 0 ≠ 0 := by
    rw [hF0]
    exact one_ne_zero
  have hJ := han.meromorphicOn.circleAverage_log_norm hr.ne'
  have htrail : meromorphicTrailingCoeffAt F 0 = 1 := by
    rw [(han 0 h0mem).meromorphicTrailingCoeffAt_of_ne_zero hF00, hF0]
  have hdiv0 : MeromorphicOn.divisor F (closedBall 0 |r|) 0 = 0 := by
    rw [han.meromorphicOn.divisor_apply h0mem,
      (han 0 h0mem).meromorphicOrderAt_eq, (han 0 h0mem).analyticOrderAt_eq_zero.2 hF00]
    simp
  rw [htrail, hdiv0] at hJ
  simp only [norm_one, Real.log_one, Int.cast_zero, zero_mul, add_zero, zero_sub,
    norm_neg] at hJ
  have hnonneg : ∀ u, 0 ≤ (MeromorphicOn.divisor F (closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u) ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · rw [mem_closedBall_zero_iff, hab] at hu
        refine Real.log_nonneg ?_
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
        exact hu
    · simp [hu]
  have hdiv1 : ∀ u ∈ Z, 1 ≤ MeromorphicOn.divisor F (closedBall 0 |r|) u := by
    intro u hu
    have humem : u ∈ closedBall (0 : ℂ) |r| := by
      rw [mem_closedBall_zero_iff, hab]
      exact (hZ u hu).2
    have hne : analyticOrderAt F u ≠ ⊤ :=
      han.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected h0mem
        humem (by rw [(han 0 h0mem).analyticOrderAt_eq_zero.2 hF00]; exact ENat.zero_ne_top)
    have hne0 : analyticOrderAt F u ≠ 0 :=
      (han u humem).analyticOrderAt_ne_zero.2 (hZ u hu).1
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne0 (by rw [← hn, Nat.cast_zero])
    rw [han.meromorphicOn.divisor_apply humem, (han u humem).meromorphicOrderAt_eq, ← hn]
    simpa using Nat.one_le_iff_ne_zero.2 hn0
  have hsum : ∑ u ∈ Z, Real.log (r / ‖u‖) ≤
      ∑ᶠ u, (MeromorphicOn.divisor F (closedBall 0 |r|) u : ℝ) * Real.log (r * ‖u‖⁻¹) := by
    set D := MeromorphicOn.divisor F (closedBall 0 |r|)
    have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ Z)]
    · refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun u _ _ ↦ hnonneg u)
      have h1 : (1 : ℝ) ≤ D u := mod_cast hdiv1 u hu
      have h2 : 0 ≤ Real.log (r * ‖u‖⁻¹) := by
        rcases eq_or_ne u 0 with rfl | hu0
        · simp
        refine Real.log_nonneg ?_
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
        exact (hZ u hu).2
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left h2 h1
    · intro u hu
      rw [Finset.coe_union, hfin.coe_toFinset]
      refine Or.inl fun h ↦ hu ?_
      simp [h]
  have hsph : sphere (0 : ℂ) |r| ⊆ closedBall 0 |r| := sphere_subset_closedBall
  have hmean : Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 r ≤ Real.log L / 2 := by
    set a : ℝ := (2 * L)⁻¹ with ha
    set b : ℝ := (Real.log L - 1) / 2 with hb
    have h1 : Real.circleAverage (fun z ↦ Real.log ‖F z‖) 0 r ≤
        Real.circleAverage (fun z ↦ a • ‖F z‖ ^ 2 + b) 0 r := by
      refine Real.circleAverage_mono (han.mono hsph).meromorphicOn.circleIntegrable_log_norm
        (ContinuousOn.circleIntegrable' ?_) fun z _ ↦ ?_
      · exact (((han.continuousOn.mono hsph).norm.pow 2).const_smul a).add continuousOn_const
      rcases eq_or_ne (F z) 0 with h | h
      · have : 0 ≤ b := by
          rw [hb]
          linarith
        simpa [h] using this
      have hn : 0 < ‖F z‖ ^ 2 := pow_pos (norm_pos_iff.2 h) 2
      have h2 := Real.log_le_sub_one_of_pos (div_pos hn hL0)
      rw [Real.log_div hn.ne' hL0.ne', Real.log_pow, Nat.cast_ofNat] at h2
      have h3 : a * ‖F z‖ ^ 2 = ‖F z‖ ^ 2 / L / 2 := by
        rw [ha]
        field_simp
      rw [smul_eq_mul, h3, hb]
      linarith
    have h2 : Real.circleAverage (fun z ↦ a • ‖F z‖ ^ 2 + b) 0 r =
        a * Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r + b := by
      have hci' : CircleIntegrable (fun z ↦ a • ‖F z‖ ^ 2) 0 r :=
        ContinuousOn.circleIntegrable' (((han.continuousOn.mono hsph).norm.pow 2).const_smul a)
      rw [Real.circleAverage_fun_add hci' (circleIntegrable_const b 0 r),
        Real.circleAverage_fun_smul, Real.circleAverage_const, smul_eq_mul]
    have h3 : a * Real.circleAverage (fun z ↦ ‖F z‖ ^ 2) 0 r ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left hA (by positivity)).trans_eq ?_
      rw [ha]
      field_simp
    refine h1.trans (h2.le.trans ?_)
    rw [hb]
    linarith
  exact hsum.trans (hJ ▸ hmean)

/-- Jensen's formula in invariant form: for an interpolating sequence the sums
`∑ log (s / ρ(a, b))` over the points at distance less than `s` from a point `b` of the sequence are
at most `τ log (1/(1 - s)) + C`. -/
theorem exists_sum_log_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, ∀ b ∈ Λ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ a ≠ b ∧ HMD.rho a b < s) →
      ∑ a ∈ F, Real.log (s / HMD.rho a b) ≤ τ * Real.log (1 / (1 - s)) + C := by
  classical
  obtain ⟨C₀, hC₀, hdual⟩ := exists_dual_of_isInterpolatingBergman hΛ h
  obtain ⟨K₁, hK₁, hcv⟩ := exists_lintegral_comp_mob_le hτ
  obtain ⟨K, -, hrad⟩ := exists_radius τ (M := K₁ * C₀) (mul_nonneg hK₁.le hC₀)
  set K' : ℝ := max K (Real.exp 1)
  have hK'e : Real.exp 1 ≤ K' := le_max_right _ _
  have hK'0 : 0 < K' := (Real.exp_pos 1).trans_le hK'e
  refine ⟨Real.log K' / 2 + τ * Real.log 2, fun b hb s hs F hF ↦ ?_⟩
  obtain ⟨f, hf, hfb, hfa, hfn⟩ := hdual b hb
  have hb𝔻 := hΛ hb
  have hb1 : 0 < 1 - ‖b‖ := sub_pos.2 (mem_ball_zero_iff.1 hb𝔻)
  set G : ℂ → ℂ := fun w ↦ f (HMD.mob b w) with hG
  have hGd : DifferentiableOn ℂ G 𝔻 :=
    hf.differentiableOn.comp (fun w hw ↦ (HMD.analyticAt_mob hb𝔻
      (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt)
      fun w hw ↦ HMD.mob_mem hb𝔻 hw
  have hG0 : G 0 = 1 := by
    have : HMD.mob b 0 = b := by simp [HMD.mob]
    rw [hG]
    simp only [this, hfb]
  have hGn : (∫⁻ w in 𝔻, ‖G w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (2 * τ - 1))) ≤
      ENNReal.ofReal (K₁ * C₀) := by
    have hp : 0 < (1 - ‖b‖) ^ (2 * τ + 1) := Real.rpow_pos_of_pos hb1 _
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hp).ne'
      ENNReal.ofReal_ne_top).1 ?_
    refine (hcv f b hb𝔻).trans ((mul_le_mul_right hfn _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hK₁.le, ← ENNReal.ofReal_mul hp.le]
    congr 1
    ring
  have key : ∀ t ∈ Ico (1 / 2 : ℝ) 1, (∀ a ∈ F, HMD.rho a b < t) →
      ∑ a ∈ F, Real.log (t / HMD.rho a b) ≤ τ * Real.log (1 / (1 - t)) + Real.log K' / 2 := by
    intro t ht hFt
    obtain ⟨r, hr, hA⟩ := hrad G hGd hGn t ht
    have ht1 : 0 < 1 - t := sub_pos.2 ht.2
    have hr0 : 0 < r := by linarith [ht.1, hr.1]
    have hr1 : r < 1 := by linarith [ht.2, hr.2]
    have hpow1 : 1 ≤ (1 - t) ^ (-(2 * τ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht1 (by linarith [ht.1]) (by linarith)
    have hpow0 : 0 < (1 - t) ^ (-(2 * τ)) := zero_lt_one.trans_le hpow1
    set L : ℝ := K' * (1 - t) ^ (-(2 * τ)) with hL
    have hLe : Real.exp 1 ≤ L := hK'e.trans (le_mul_of_one_le_right hK'0.le hpow1)
    have hAL : Real.circleAverage (fun z ↦ ‖G z‖ ^ 2) 0 r ≤ L :=
      hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0.le)
    have hmem : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hΛ (hF a ha).1
    have hinj : InjOn (HMD.mob b) F := (HMD.mob_injOn hb𝔻).mono hmem
    have hJ := sum_log_le_of_circleAverage_le hr0 hr1 hGd hG0 hLe hAL (F.image (HMD.mob b)) (by
      intro u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨?_, ?_⟩
      · rw [hG]
        simp only [HMD.mob_mob hb𝔻 (ball_subset_closedBall (hmem a ha))]
        exact hfa a (hF a ha).1 (hF a ha).2.1
      · rw [HMD.norm_mob']
        exact ((hFt a ha).trans hr.1).le)
    rw [Finset.sum_image hinj] at hJ
    simp only [HMD.norm_mob'] at hJ
    have hlog : Real.log L / 2 = τ * Real.log (1 / (1 - t)) + Real.log K' / 2 := by
      rw [hL, Real.log_mul hK'0.ne' hpow0.ne', Real.log_rpow ht1, one_div, Real.log_inv]
      ring
    rw [← hlog]
    refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_) hJ
    have hρ : 0 < HMD.rho a b := by
      rw [HMD.rho_comm]
      exact HMD.rho_pos hb𝔻 (ball_subset_closedBall (hmem a ha)) (hF a ha).2.1.symm
    have ht0 : 0 < t := by linarith [ht.1]
    exact Real.log_le_log (div_pos ht0 hρ) (div_le_div_of_nonneg_right hr.1.le hρ.le)
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have hlogs : 0 ≤ Real.log (1 / (1 - s)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hs1]
    linarith [hs.1]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases le_or_gt (1 / 2) s with hs2 | hs2
  · have h1 := key s ⟨hs2, hs.2⟩ fun a ha ↦ (hF a ha).2.2
    have h2 := mul_nonneg hτ.le hlog2
    linarith
  · have h1 := key (1 / 2) ⟨le_rfl, by norm_num⟩ fun a ha ↦ (hF a ha).2.2.trans hs2
    rw [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h1
    have h2 : ∑ a ∈ F, Real.log (s / HMD.rho a b) ≤
        ∑ a ∈ F, Real.log (1 / 2 / HMD.rho a b) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hρ : 0 < HMD.rho a b := by
        rw [HMD.rho_comm]
        exact HMD.rho_pos hb𝔻 (ball_subset_closedBall (hΛ (hF a ha).1)) (hF a ha).2.1.symm
      exact Real.log_le_log (div_pos hs.1 hρ) (div_le_div_of_nonneg_right hs2.le hρ.le)
    have h3 := mul_nonneg hτ.le hlogs
    linarith

/-- **Theorem 2.4**, a part of the necessity: if the separated sequence `Λ` is interpolating for
`B_τ`, then `D⁺_S(Λ) ≤ τ`. (The theorem of Seip says that `D⁺_S(Λ) < τ`, and that this is
sufficient.) -/
theorem upperDensity_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : HMD.IsSeparatedSeq Λ)
    (h : IsInterpolatingBergman τ Λ) : HMD.upperDensity Λ ≤ ENNReal.ofReal τ := by
  classical
  by_contra! hlt
  obtain ⟨β, -, hτβ, hβ⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlt
  have hτβ' : τ < β := (ENNReal.ofReal_lt_ofReal_iff'.1 hτβ).1
  obtain ⟨C, -, hfreq⟩ := HMD.exists_le_center hΛ hβ
  obtain ⟨C', hC'⟩ := exists_sum_log_le_of_isInterpolatingBergman hτ hΛ.subset h
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨Cn, hCn, hcard⟩ := HMD.exists_card_le hδ hδ1
  have hlim : Tendsto (fun r : ℝ ↦ (β - τ) * Real.log (1 / (1 - r))) (𝓝[<] 1) atTop := by
    refine Tendsto.const_mul_atTop (sub_pos.2 hτβ') (Real.tendsto_log_atTop.comp ?_)
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.const_sub 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.2 (mem_Iio.1 hr)
    simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (1 / 2 : ℝ) 1 ∧
      C + C' + 2 * Cn < (β - τ) * Real.log (1 / (1 - r)) :=
    Filter.Eventually.and (Ioo_mem_nhdsLT (by norm_num)) (hlim.eventually_gt_atTop _)
  obtain ⟨r, ⟨b, hb, F, hF, hsum⟩, hr, hbig⟩ := (hfreq.and_eventually hev).exists
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : 0 < 1 - r := sub_pos.2 hr.2
  have hb𝔻 := hΛ.subset hb
  have hne : ∀ a ∈ F, a ≠ b := by
    rintro a ha rfl
    have := (hF a ha).2.1
    rw [HMD.rho_self] at this
    norm_num at this
  have h1 := hC' b hb r ⟨hr0, hr.2⟩ F fun a ha ↦ ⟨(hF a ha).1, hne a ha, (hF a ha).2.2⟩
  have hgreen : ∑ a ∈ F, HMD.green a b =
      ∑ a ∈ F, Real.log (r / HMD.rho a b) + F.card * Real.log (1 / r) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hρ : HMD.rho a b ≠ 0 := by linarith [(hF a ha).2.1]
    rw [HMD.green, Real.log_div hr0.ne' hρ, one_div, Real.log_inv]
    ring
  have hinj : InjOn (HMD.mob b) F :=
    (HMD.mob_injOn hb𝔻).mono fun a ha ↦ hΛ.subset (hF a ha).1
  have hcount : (F.card : ℝ) ≤ Cn / (1 - r) := by
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : ((F.image (HMD.mob b) : Finset ℂ) : Set ℂ) ⊆ HMD.mob b '' Λ := by
      rw [Finset.coe_image]
      exact image_mono fun a ha ↦ (hF a ha).1
    have himg := hsep.image_mob hb𝔻
    refine hcard _ ⟨hsub.trans himg.subset, fun x hx y hy hxy ↦
      himg.separated x (hsub hx) y (hsub hy) hxy⟩ r ⟨hr0.le, hr.2⟩ fun u hu ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    rw [HMD.norm_mob']
    exact (hF a ha).2.2.le
  have hlogr : Real.log (1 / r) ≤ 2 * (1 - r) := by
    refine (Real.log_le_sub_one_of_pos (one_div_pos.2 hr0)).trans ?_
    rw [div_sub_one hr0.ne', div_le_iff₀ hr0]
    nlinarith [hr.1]
  have hlogr0 : 0 ≤ Real.log (1 / r) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hr0]
    exact hr.2.le
  have h2 : (F.card : ℝ) * Real.log (1 / r) ≤ 2 * Cn := by
    refine (mul_le_mul hcount hlogr hlogr0 (div_nonneg hCn.le hr1.le)).trans_eq ?_
    field_simp
  linarith

/-- The same condition in terms of harmonic measure: if the separated sequence `Λ` is interpolating
for `B_τ`, then `D⁺_h(Λ) ≤ τ`. -/
theorem upperHarmonicDensity_le_of_isInterpolatingBergman (hτ : 0 < τ)
    (hΛ : HMD.IsSeparatedSeq Λ) (h : IsInterpolatingBergman τ Λ) :
    HMD.upperHarmonicDensity Λ ≤ ENNReal.ofReal τ := by
  exact (HMD.upperHarmonicDensity_le_upperDensity hΛ).trans
    (upperDensity_le_of_isInterpolatingBergman hτ hΛ h)

end DHM

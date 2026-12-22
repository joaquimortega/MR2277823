/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Jones
public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Density
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Uniqueness
public import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Least harmonic majorants

For a bounded holomorphic `g` the least harmonic majorant of `|g|` is the Poisson integral of its
boundary values. With `g(z) = -4 / (z + i)²` this gives `c_J(Z) ≤ c_HJ(Z)`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

open TauCeti

variable {ι : Type*} {Z : ι → ℂ}

/-- The semigroup property of the Poisson kernel: `∫ P(z, t) P(t + iδ, s) dt = P(z + iδ, s)`. -/
private theorem lintegral_poissonKernel_mul_poissonKernel {δ : ℝ} (hδ : 0 < δ) (s : ℝ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) *
        ENNReal.ofReal (upperHalfPlanePoissonKernel (t + δ * I) s) =
      ENNReal.ofReal (upperHalfPlanePoissonKernel (z + δ * I) s) := by
  set G : ℂ → ℂ := fun w ↦ (Real.pi : ℂ)⁻¹ * ((s : ℂ) - (w + δ * I))⁻¹ with hG_def
  have him : ∀ w : ℂ, ((s : ℂ) - (w + δ * I)).im = -(w.im + δ) := fun w ↦ by simp
  have hne : ∀ w : ℂ, 0 ≤ w.im → (s : ℂ) - (w + δ * I) ≠ 0 := fun w hw h ↦ by
    have := congrArg Complex.im h
    rw [him, zero_im] at this
    linarith
  have hG : ∀ w : ℂ, (G w).im = upperHalfPlanePoissonKernel (w + δ * I) s := fun w ↦ by
    rw [upperHalfPlanePoissonKernel_eq]
    simp only [hG_def]
    rw [← ofReal_inv, im_ofReal_mul, inv_im, him]
    simp [div_eq_mul_inv]
    ring
  have hd : DifferentiableOn ℂ G {w | 0 ≤ w.im} := fun w hw ↦
    (((show DifferentiableAt ℂ (fun w : ℂ ↦ (s : ℂ) - (w + δ * I)) w by fun_prop).fun_inv
      (hne w hw)).const_mul _).differentiableWithinAt
  have hnn : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel (t + δ * I) s := fun t ↦
    upperHalfPlanePoissonKernel_nonneg (by simpa using hδ.le) s
  have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
    upperHalfPlanePoissonKernel_nonneg (le_of_lt hz)
  have key := im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn (G := G)
    (S := Real.pi⁻¹ * δ⁻¹) (hd.mono fun w (hw : 0 < w.im) ↦ hw.le) hd.continuousOn
    (fun w hw ↦ by
      simp only [hG_def, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      gcongr
      have h1 := abs_im_le_norm ((s : ℂ) - (w + δ * I))
      have hw' : 0 < w.im := hw
      rw [him, abs_neg, abs_of_pos (by linarith)] at h1
      linarith)
    (fun x ↦ by rw [hG]; exact hnn x) hz
  simp only [hG] at key
  have hm : AEMeasurable fun t : ℝ ↦ upperHalfPlanePoissonKernel (t + δ * I) s :=
    (measurable_uncurry_upperHalfPlanePoissonKernel.comp
      (f := fun t : ℝ ↦ ((t : ℂ) + δ * I, s)) (by fun_prop)).aemeasurable
  rw [upperHalfPlanePoissonIntegral_def,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hm (.of_forall hnn)] at key
  simp only [smul_eq_mul] at key
  have hpos : 0 < upperHalfPlanePoissonKernel (z + δ * I) s :=
    upperHalfPlanePoissonKernel_pos (by simpa using add_pos (show 0 < z.im from hz) hδ) s
  have hint : Integrable fun t : ℝ ↦
      upperHalfPlanePoissonKernel (t + δ * I) s * upperHalfPlanePoissonKernel z t := by
    by_contra h
    rw [integral_undef h] at key
    exact hpos.ne' key
  rw [key, ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun t ↦ mul_nonneg (hnn t) (hPz t))]
  refine lintegral_congr fun t ↦ ?_
  rw [mul_comm, ENNReal.ofReal_mul (hnn t)]

/-- A nonnegative harmonic function `v` dominates the Poisson integral of its values on a horizontal
line: `∫ P(z, t) v(t + iδ) dt ≤ v(z + iδ)`, and the integral converges. -/
theorem integral_poissonKernel_mul_le {v : ℂ → ℝ} (hv : HarmonicOnNhd v upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ v z) {δ : ℝ} (hδ : 0 < δ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    Integrable (fun t : ℝ ↦ TauCeti.upperHalfPlanePoissonKernel z t * v (t + δ * I)) ∧
      ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * v (t + δ * I) ≤ v (z + δ * I) := by
  obtain ⟨c, ν, hc, hν, hrep⟩ := exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hv h0
  have := hν.isFiniteMeasureOnCompacts
  have hzim : 0 < z.im := hz
  have hw : ∀ t : ℝ, (t : ℂ) + δ * I ∈ upperHalfPlaneSet := fun t ↦
    add_mul_I_mem_upperHalfPlaneSet t hδ
  have hzδ : z + δ * I ∈ upperHalfPlaneSet := by
    simpa [upperHalfPlaneSet] using add_pos hzim hδ
  have hP : ∀ t s : ℝ, 0 ≤ upperHalfPlanePoissonKernel (t + δ * I) s := fun t s ↦
    upperHalfPlanePoissonKernel_nonneg (le_of_lt (hw t)) s
  have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
    upperHalfPlanePoissonKernel_nonneg hzim.le
  have hQ : ∀ s : ℝ, 0 ≤ upperHalfPlanePoissonKernel (z + δ * I) s :=
    upperHalfPlanePoissonKernel_nonneg (le_of_lt hzδ)
  have hcont : Continuous fun t : ℝ ↦ v (t + δ * I) :=
    continuous_iff_continuousAt.2 fun t ↦
      (hv _ (hw t)).1.continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) + δ * I) (by fun_prop)
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ upperHalfPlanePoissonKernel z t * v (t + δ * I)) :=
    ((measurable_upperHalfPlanePoissonKernel z).mul hcont.measurable).aestronglyMeasurable
  have h0' : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t * v (t + δ * I) := fun t ↦
    mul_nonneg (hPz t) (h0 _ (hw t))
  have hmeas : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (upperHalfPlanePoissonKernel z q.1) *
      ENNReal.ofReal (upperHalfPlanePoissonKernel (q.1 + δ * I) q.2) := by
    refine ((measurable_upperHalfPlanePoissonKernel z).comp measurable_fst).ennreal_ofReal.mul
      (Measurable.ennreal_ofReal ?_)
    exact measurable_uncurry_upperHalfPlanePoissonKernel.comp
      (f := fun q : ℝ × ℝ ↦ ((q.1 : ℂ) + δ * I, q.2)) (by fun_prop)
  have hsplit : ∀ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t * v (t + δ * I)) =
      ENNReal.ofReal (c * δ) * ENNReal.ofReal (upperHalfPlanePoissonKernel z t) +
        ∫⁻ s, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) *
          ENNReal.ofReal (upperHalfPlanePoissonKernel (t + δ * I) s) ∂ν := by
    intro t
    have hint := hν.integrable_upperHalfPlanePoissonKernel (t + δ * I)
    have hnn : 0 ≤ upperHalfPlanePoissonIntegral ν (t + δ * I) := by
      rw [upperHalfPlanePoissonIntegral_def]
      exact integral_nonneg (hP t)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (hP t)),
      ← upperHalfPlanePoissonIntegral_def, hrep _ (hw t), ENNReal.ofReal_mul (hPz t),
      show ((t : ℂ) + δ * I).im = δ by simp,
      ENNReal.ofReal_add (mul_nonneg hc hδ.le) hnn, mul_add, mul_comm (ENNReal.ofReal (c * δ))]
  have hnnQ : 0 ≤ upperHalfPlanePoissonIntegral ν (z + δ * I) := by
    rw [upperHalfPlanePoissonIntegral_def]
    exact integral_nonneg hQ
  have htot : ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t * v (t + δ * I)) =
      ENNReal.ofReal (c * δ + upperHalfPlanePoissonIntegral ν (z + δ * I)) := by
    have hone : ∫⁻ t : ℝ, ENNReal.ofReal (upperHalfPlanePoissonKernel z t) = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z) (.of_forall hPz),
        integral_upperHalfPlanePoissonKernel hzim, ENNReal.ofReal_one]
    rw [lintegral_congr hsplit, lintegral_add_left
      ((measurable_upperHalfPlanePoissonKernel z).ennreal_ofReal.const_mul _),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone, mul_one,
      lintegral_lintegral_swap hmeas.aemeasurable,
      lintegral_congr fun s ↦ lintegral_poissonKernel_mul_poissonKernel hδ s hz,
      ← ofReal_integral_eq_lintegral_ofReal
        (hν.integrable_upperHalfPlanePoissonKernel (z + δ * I)) (.of_forall hQ),
      ← upperHalfPlanePoissonIntegral_def, ENNReal.ofReal_add (mul_nonneg hc hδ.le) hnnQ]
  have hle : c * δ + upperHalfPlanePoissonIntegral ν (z + δ * I) ≤ v (z + δ * I) := by
    rw [hrep _ hzδ, show (z + δ * I).im = z.im + δ by simp]
    gcongr
    linarith
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm (.of_forall h0')).1
    (htot ▸ ENNReal.ofReal_ne_top), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0') hm, htot,
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hc hδ.le) hnnQ)]
  exact hle

/-- The least harmonic majorant of `|g|`, for `g` bounded and holomorphic, is the Poisson integral
of the modulus `p` of its vertical boundary values. -/
theorem isLeastHarmonicMajorant_of_bounded {g : ℂ → ℂ} {C : ℝ}
    (hg : DifferentiableOn ℂ g upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ C)
    {p : ℝ → ℝ} (hp : ∀ᵐ t : ℝ, Tendsto (fun y : ℝ ↦ ‖g (t + y * I)‖) (𝓝[>] 0) (𝓝 (p t))) :
    IsLeastHarmonicMajorant g
      (fun z ↦ ∫ t : ℝ, TauCeti.upperHalfPlanePoissonKernel z t * p t) := by
  have happ : ∀ t : ℝ, Tendsto (fun y : ℝ ↦ (t : ℂ) + y * I) (𝓝[>] 0)
      (nontangentialFilter 1 t) := by
    intro t
    rw [nontangentialFilter_def]
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun y : ℝ ↦ (t : ℂ) + y * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [mem_nontangentialCone]
      have hy' : 0 < y := hy
      simp [hy']
  have hpg : p =ᵐ[volume] fun t ↦ ‖upperHalfPlaneBoundaryFun g t‖ := by
    filter_upwards [hp, ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun hg hC]
      with t h1 h2
    exact tendsto_nhds_unique h1 ((h2 1).norm.comp (happ t))
  have hpm : AEMeasurable p :=
    (aestronglyMeasurable_upperHalfPlaneBoundaryFun hg hC).norm.aemeasurable.congr hpg.symm
  have hp0 : 0 ≤ᵐ[volume] p := by
    filter_upwards [hpg] with t ht
    simp [ht]
  refine ⟨?_, fun z hz ↦ ?_, fun v hv hgv z hz ↦ ?_⟩
  · have : (fun z ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t) =
        upperHalfPlanePoissonIntegral (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) := by
      funext z
      rw [upperHalfPlanePoissonIntegral_def,
        TauCeti.MeasureTheory.integral_withDensity_ofReal hpm hp0]
      simp_rw [smul_eq_mul, mul_comm]
    rw [this]
    exact harmonicOnNhd_upperHalfPlanePoissonIntegral _
  · rw [eq_upperHalfPlanePoissonIntegralFun_upperHalfPlaneBoundaryFun hg hC hz,
      upperHalfPlanePoissonIntegralFun_def]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards [hpg] with t ht
    rw [norm_smul, Real.norm_of_nonneg (upperHalfPlanePoissonKernel_nonneg (le_of_lt hz) t), ht]
  · set δ : ℕ → ℝ := fun n ↦ 1 / (n + 1)
    have hδ : ∀ n, 0 < δ n := fun n ↦ by positivity
    have hδ0 : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall hδ⟩
    have hw : ∀ n (t : ℝ), (t : ℂ) + δ n * I ∈ upperHalfPlaneSet := fun n t ↦
      add_mul_I_mem_upperHalfPlaneSet t (hδ n)
    have hPz : ∀ t : ℝ, 0 ≤ upperHalfPlanePoissonKernel z t :=
      upperHalfPlanePoissonKernel_nonneg (le_of_lt hz)
    have hPint := isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel z
    have hgcont : ∀ n, Continuous fun t : ℝ ↦ ‖g (t + δ n * I)‖ := fun n ↦
      (hg.continuousOn.comp_continuous (by fun_prop) (hw n)).norm
    have hgm : ∀ n, AEStronglyMeasurable
        (fun t : ℝ ↦ upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖) := fun n ↦
      ((measurable_upperHalfPlanePoissonKernel z).mul
        (hgcont n).measurable).aestronglyMeasurable
    have hbound : ∀ n (t : ℝ), ‖upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖‖ ≤
        upperHalfPlanePoissonKernel z t * C := fun n t ↦ by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg (hPz t)]
      exact mul_le_mul_of_nonneg_left (hC _ (hw n t)) (hPz t)
    have hlim : Tendsto (fun n ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * ‖g (t + δ n * I)‖)
        atTop (𝓝 (∫ t : ℝ, upperHalfPlanePoissonKernel z t * p t)) := by
      refine tendsto_integral_of_dominated_convergence _ hgm (hPint.mul_const C)
        (fun n ↦ .of_forall (hbound n)) ?_
      filter_upwards [hp] with t ht
      exact (ht.comp hδ0).const_mul _
    have hvlim : Tendsto (fun n ↦ v (z + δ n * I)) atTop (𝓝 (v z)) := by
      refine (hv z hz).1.continuousAt.tendsto.comp ?_
      have : Continuous fun y : ℝ ↦ z + y * I := by fun_prop
      have h := (this.tendsto 0).comp (hδ0.mono_right nhdsWithin_le_nhds)
      rwa [ofReal_zero, zero_mul, add_zero] at h
    refine le_of_tendsto_of_tendsto' hlim hvlim fun n ↦ ?_
    have hv0 : ∀ w ∈ upperHalfPlaneSet, 0 ≤ v w := fun w hw ↦ (norm_nonneg _).trans (hgv w hw)
    obtain ⟨hvi, hvle⟩ := integral_poissonKernel_mul_le hv hv0 (hδ n) hz
    exact (integral_mono ((hPint.mul_const C).mono' (hgm n) (.of_forall (hbound n))) hvi
      fun t ↦ mul_le_mul_of_nonneg_left (hgv _ (hw n t)) (hPz t)).trans hvle

/-- The function `g(z) = -4 / (z + i)²` is admissible, and the least harmonic majorant of `|g|` is
`4 (y + 1) / |z + i|²`, where `y = Im z`. -/
theorem isAdmissible_neg_four_div :
    IsAdmissible (fun z ↦ -4 / (z + I) ^ 2) (fun z ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) := by
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ -4 / (z + I) ^ 2) upperHalfPlaneSet := fun w hw ↦
    ((differentiableAt_const _).fun_div
      (by fun_prop : DifferentiableAt ℂ (fun z : ℂ ↦ (z + I) ^ 2) w)
      (pow_ne_zero 2 (add_I_ne_zero_of_im_nonneg (le_of_lt hw)))).differentiableWithinAt
  have hC : ∀ z ∈ upperHalfPlaneSet, ‖-4 / (z + I) ^ 2‖ ≤ 4 := fun w hw ↦ by
    rw [norm_div, norm_neg, norm_pow, RCLike.norm_ofNat]
    exact div_le_self (by norm_num) (one_le_pow₀ (one_le_norm_add_I_of_im_nonneg (le_of_lt hw)))
  have hb : ∀ t : ℝ, ‖-4 / ((t : ℂ) + I) ^ 2‖ = 4 / (t ^ 2 + 1) := fun t ↦ by
    rw [norm_div, norm_neg, norm_pow, RCLike.norm_ofNat, ← normSq_eq_norm_sq]
    simp [normSq_apply, sq]
  have hleast := isLeastHarmonicMajorant_of_bounded hg hC (p := fun t ↦ 4 / (t ^ 2 + 1))
    (.of_forall fun t ↦ by
      have hc : ContinuousAt (fun y : ℝ ↦ ‖-4 / ((t : ℂ) + y * I + I) ^ 2‖) 0 :=
        (ContinuousAt.div₀ continuousAt_const
          (by fun_prop : ContinuousAt (fun y : ℝ ↦ ((t : ℂ) + y * I + I) ^ 2) 0)
          (pow_ne_zero 2 (add_I_ne_zero_of_im_nonneg (by simp)))).norm
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ofReal_zero, zero_mul, add_zero, hb] at this)
  have heq : EqOn (fun z : ℂ ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2)
      (fun z ↦ ∫ t : ℝ, upperHalfPlanePoissonKernel z t * (4 / (t ^ 2 + 1)))
      upperHalfPlaneSet := by
    intro z hz
    set G : ℂ → ℂ := fun w ↦ -4 / (w + I) with hG_def
    have hGim : ∀ w : ℂ, (G w).im = 4 * (w.im + 1) / ‖w + I‖ ^ 2 := fun w ↦ by
      rw [← normSq_eq_norm_sq]
      simp [hG_def, div_eq_mul_inv, inv_im]
      ring
    have hGb : ∀ x : ℝ, (G x).im = 4 / (x ^ 2 + 1) := fun x ↦ by
      rw [hGim, ← normSq_eq_norm_sq]
      simp [normSq_apply, sq]
    have hGd : DifferentiableOn ℂ G {w | 0 ≤ w.im} := fun w hw ↦
      ((differentiableAt_const (-4 : ℂ)).fun_div
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w + I) w)
        (add_I_ne_zero_of_im_nonneg hw)).differentiableWithinAt
    have := im_eq_upperHalfPlanePoissonIntegral_withDensity_of_continuousOn (G := G) (S := 4)
      (hGd.mono fun w (hw : 0 < w.im) ↦ hw.le) hGd.continuousOn
      (fun w hw ↦ by
        rw [hG_def, norm_div, norm_neg, RCLike.norm_ofNat]
        exact div_le_self (by norm_num) (one_le_norm_add_I_of_im_nonneg (le_of_lt hw)))
      (fun x ↦ by rw [hGb]; positivity) hz
    simp only [hGb] at this
    rw [hGim, upperHalfPlanePoissonIntegral_def,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (Measurable.aemeasurable (by fun_prop)) (.of_forall fun x ↦ by positivity)] at this
    simpa only [smul_eq_mul, mul_comm] using this
  refine ⟨hg, ?_, ?_, fun w hw ↦ ?_, fun v hv hgv w hw ↦ ?_⟩
  · rw [← two_mul, mul_pow, I_sq]
    norm_num
  · intro w hw
    exact (harmonicAt_congr_nhds (heq.eventuallyEq_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds hw))).2 (hleast.harmonic w hw)
  · exact (hleast.norm_le w hw).trans_eq (heq hw).symm
  · exact (heq hw).trans_le (hleast.le_of_harmonic v hv hgv w hw)

/-- With `g(z) = -4 / (z + i)²`, `c_J(Z, g)` is `c_HJ(Z)`. -/
theorem jonesConstOf_eq_havinJonesConst (hZ : IsSequence Z) :
    jonesConstOf Z (fun z ↦ 4 * (z.im + 1) / ‖z + I‖ ^ 2) = havinJonesConst Z := by
  refine iSup_congr fun n ↦ tsum_congr fun j ↦ ?_
  dsimp only
  congr 2
  have hj := hZ.im_pos j
  have hj' : ((Z j).im : ℂ) ≠ 0 := ofReal_ne_zero.2 hj.ne'
  have him : (toI (Z j) (Z n)).im = (Z n).im / (Z j).im := by
    simp [toI, div_ofReal_im]
  have hadd : toI (Z j) (Z n) + I = (Z n - conj (Z j)) / ((Z j).im : ℂ) := by
    rw [toI, eq_div_iff hj', add_mul, div_mul_cancel₀ _ hj']
    apply Complex.ext <;> simp
  have hne : ‖Z j - conj (Z n)‖ ≠ 0 := norm_ne_zero_iff.2 (sub_conj_ne_zero hj (hZ.im_pos n))
  rw [him, hadd, norm_div, norm_real, Real.norm_of_nonneg hj.le, norm_sub_conj_comm (Z n)]
  field_simp
  ring

/-- The third inequality of (3): `c_J(Z) ≤ c_HJ(Z)`. -/
theorem jonesConst_le_havinJonesConst (hZ : IsSequence Z) :
    jonesConst Z ≤ havinJonesConst Z := by
  refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le isAdmissible_neg_four_div ?_))
  exact (jonesConstOf_eq_havinJonesConst hZ).le

/-- The last inequality of (3): `c_HJ(Z) ≤ 2 c_H(Z)`. -/
theorem havinJonesConst_le_two_mul_havinConst (hZ : IsSequence Z) :
    havinJonesConst Z ≤ 2 * havinConst Z := by
  refine iSup_le fun n ↦ le_trans ?_ (mul_le_mul_right (le_iSup _ n) 2)
  rw [← ENNReal.tsum_mul_left]
  refine le_trans (tsum_le_tsum fun j ↦ ?_)
    (tsum_comp_le_tsum_of_injective Subtype.val_injective _)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_sub_conj_comm (Z n), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hj := hZ.im_pos j
  nlinarith [mul_le_mul_of_nonneg_left j.property hj.le]

/-- **Theorem 2**, the upper bound `k ≤ e`: `M(Z) ≤ e c_HJ(Z)`. -/
theorem interpConst_le_exp_mul_havinJonesConst [Countable ι] (hZ : IsSequence Z) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * havinJonesConst Z :=
  (interpConst_le_exp_mul_jonesConst hZ).trans
    (mul_le_mul_right (jonesConst_le_havinJonesConst hZ) _)

end CI

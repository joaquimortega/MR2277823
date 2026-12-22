/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Disc
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Sums over separated sequences

Sums over `δ`-separated finite sets are compared with integrals with respect to the invariant
measure `dm(w) / (1 - |w|²)²`. All constants depend only on `δ`.

## Implementation notes

* The comparison of sums with integrals uses, instead of the pseudohyperbolic disks
  `ρ(a, w) < δ / 2`, the Euclidean disks of centre `a` and radius `(δ / 4) (1 - |a|)` contained in
  them: their measure is explicit.
* In `exists_sum_rpow_le` the rotation that puts `z` on the positive axis is made in the disk,
  before passing to polar coordinates, so that no periodicity of the angular integral is needed.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

/-- `Λ ⊆ 𝔻` with mutual pseudohyperbolic distances at least `δ`. -/
structure SepBy (δ : ℝ) (Λ : Set ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : Λ ⊆ 𝔻
  /-- The points are `δ`-separated. -/
  separated : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ rho a b

/-- A `δ`-separated set is a separated sequence. -/
theorem SepBy.isSeparatedSeq {δ : ℝ} {Λ : Set ℂ} (hδ : 0 < δ) (h : SepBy δ Λ) :
    IsSeparatedSeq Λ :=
  ⟨h.subset, δ, hδ, h.separated⟩

/-- A subset of a `δ`-separated set is `δ`-separated. -/
theorem SepBy.mono {δ : ℝ} {Λ Λ' : Set ℂ} (h : SepBy δ Λ) (h' : Λ' ⊆ Λ) : SepBy δ Λ' :=
  ⟨h'.trans h.subset, fun a ha b hb hab ↦ h.separated a (h' ha) b (h' hb) hab⟩

/-- A separated sequence is `δ`-separated for some `δ < 1`. -/
theorem IsSeparatedSeq.exists_sepBy {Λ : Set ℂ} (h : IsSeparatedSeq Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ SepBy δ Λ := by
  obtain ⟨δ, hδ, hsep⟩ := h.separated
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    h.subset, fun a ha b hb hab ↦ (min_le_left _ _).trans (hsep a ha b hb hab)⟩

/-- Möbius maps preserve `δ`-separated sets. -/
theorem SepBy.image_mob {δ : ℝ} {Λ : Set ℂ} (h : SepBy δ Λ) {b : ℂ} (hb : b ∈ 𝔻) :
    SepBy δ (mob b '' Λ) := by
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    exact mob_mem hb (h.subset ha)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hne
    rw [rho_mob_mob hb (h.subset ha) (h.subset hc)]
    exact h.separated a ha c hc fun hac ↦ hne (by rw [hac])

/-! ### The logarithm `log (1 / (1 - r))` -/

/-- `log (1 / (1 - r)) > 0` for `0 < r < 1`. -/
theorem log_one_div_one_sub_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / (1 - r)) :=
  Real.log_pos (one_lt_one_div (sub_pos.2 hr.2) (sub_lt_self 1 hr.1))

/-- `log (1 / (1 - r)) ≥ 0` for `0 ≤ r < 1`. -/
theorem log_one_div_one_sub_nonneg {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    0 ≤ Real.log (1 / (1 - r)) :=
  Real.log_nonneg (one_le_one_div (sub_pos.2 hr.2) (sub_le_self 1 hr.1))

/-- `y ≤ log (1 / x)` if and only if `x ≤ e^{-y}`. -/
theorem le_log_one_div_iff {x y : ℝ} (hx : 0 < x) :
    y ≤ Real.log (1 / x) ↔ x ≤ Real.exp (-y) := by
  rw [one_div, Real.log_inv, le_neg, Real.log_le_iff_le_exp hx]

/-- `log (1 / x) ≤ y` if and only if `e^{-y} ≤ x`. -/
theorem log_one_div_le_iff {x y : ℝ} (hx : 0 < x) :
    Real.log (1 / x) ≤ y ↔ Real.exp (-y) ≤ x := by
  rw [one_div, Real.log_inv, neg_le, Real.le_log_iff_exp_le hx]

/-! ### Auxiliary geometric estimates -/

/-- A point `w` pseudohyperbolically within `1/2` of `a` has `1 - |a| ≤ 3 (1 - |w|)`. -/
private theorem one_sub_norm_le_three_mul {a w : ℂ} (ha : a ∈ 𝔻) (hw : w ∈ 𝔻)
    (h : rho a w < 1 / 2) : 1 - ‖a‖ ≤ 3 * (1 - ‖w‖) := by
  have h1 := one_sub_norm_mul_le ha hw h.le
  norm_num at h1
  linarith

/-- A point `w` pseudohyperbolically within `1/2` of `a` has `1 - |a|² ≤ 6 (1 - |w|²)`. -/
private theorem one_sub_norm_sq_le_six_mul {a w : ℂ} (ha : a ∈ 𝔻) (hw : w ∈ 𝔻)
    (h : rho a w < 1 / 2) : 1 - ‖a‖ ^ 2 ≤ 6 * (1 - ‖w‖ ^ 2) := by
  have h1 := one_sub_norm_le_three_mul ha hw h
  have h2 := mem_ball_zero_iff.1 ha
  have h3 := mem_ball_zero_iff.1 hw
  nlinarith [norm_nonneg a, norm_nonneg w]

/-- `1 - ρ(·, z)²` varies by a bounded factor on pseudohyperbolic disks of radius `1/2`. -/
private theorem one_sub_rho_sq_le {a w z : ℂ} (ha : a ∈ 𝔻) (hw : w ∈ 𝔻) (hz : z ∈ 𝔻)
    (h : rho a w < 1 / 2) : 1 - rho a z ^ 2 ≤ 54 * (1 - rho w z ^ 2) := by
  have ha1 := mem_ball_zero_iff.1 ha
  have hw1 := mem_ball_zero_iff.1 hw
  have hz1 := mem_ball_zero_iff.1 hz
  have hpos := one_sub_norm_le_norm_one_sub_mul_conj (ball_subset_closedBall hz)
  have hA : 0 < ‖1 - z * conj a‖ := lt_of_lt_of_le (by linarith) (hpos a)
  have hW : 0 < ‖1 - z * conj w‖ := lt_of_lt_of_le (by linarith) (hpos w)
  -- `|a - w| ≤ 1 - |a|²`
  have haw : ‖a - w‖ ≤ 1 - ‖a‖ ^ 2 := by
    have hD : 0 < ‖1 - w * conj a‖ := (sub_pos.2 ha1).trans_le
      (one_sub_norm_le_norm_one_sub_mul_conj (ball_subset_closedBall hw) a)
    have h1 : ‖a - w‖ ≤ 1 / 2 * ‖1 - w * conj a‖ := by
      rw [rho, norm_div, div_lt_iff₀ hD] at h
      exact h.le
    have h2 : ‖1 - w * conj a‖ ≤ (1 - ‖a‖ ^ 2) + ‖a‖ * ‖a - w‖ := by
      have e : (1 : ℂ) - w * conj a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) + conj a * (a - w) := by
        push_cast
        rw [← Complex.conj_mul']
        ring
      rw [e]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg]
      nlinarith [norm_nonneg a]
    nlinarith [norm_nonneg (a - w), norm_nonneg a]
  have hdist : ‖1 - z * conj w‖ ≤ 3 * ‖1 - z * conj a‖ := by
    have e : 1 - z * conj w = (1 - z * conj a) + z * conj (a - w) := by
      rw [map_sub]
      ring
    have h1 : ‖1 - z * conj w‖ ≤ ‖1 - z * conj a‖ + ‖a - w‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg (a - w)]
    have h2 := hpos a
    nlinarith [norm_nonneg a]
  have hn := one_sub_norm_sq_le_six_mul ha hw h
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [one_sub_rho_sq ha hz, one_sub_rho_sq hw hz, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : ‖1 - z * conj w‖ ^ 2 ≤ 9 * ‖1 - z * conj a‖ ^ 2 := by
    nlinarith [norm_nonneg (1 - z * conj w)]
  calc (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) * ‖1 - z * conj w‖ ^ 2
      ≤ (6 * (1 - ‖w‖ ^ 2)) * (1 - ‖z‖ ^ 2) * (9 * ‖1 - z * conj a‖ ^ 2) := by gcongr
    _ = 54 * ((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)) * ‖1 - z * conj a‖ ^ 2 := by ring

/-! ### One-dimensional integrals and polar coordinates -/

/-- The change of variables `t = 1 - x`. -/
private theorem lintegral_Ioo_one_sub (g : ℝ → ℝ≥0∞) (h : ℝ) :
    ∫⁻ x in Ioo 0 (1 - h), g (1 - x) = ∫⁻ t in Ioo h 1, g t := by
  have e := (Measure.measurePreserving_sub_left
    (volume : Measure ℝ) 1).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding g (Ioo h 1)
  rwa [preimage_const_sub_Ioo, sub_self] at e

/-- `∫_0^{1-h} (1 - x)^p dx ≤ h^{p+1} / (-(p+1))` for `p < -1`. -/
private theorem lintegral_one_sub_rpow_le {p h : ℝ} (hp : p < -1) (hh : 0 < h) :
    ∫⁻ x in Ioo 0 (1 - h), ENNReal.ofReal ((1 - x) ^ p) ≤
      ENNReal.ofReal (-h ^ (p + 1) / (p + 1)) := by
  rw [lintegral_Ioo_one_sub (fun t ↦ ENNReal.ofReal (t ^ p)),
    ← TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hp hh]
  exact lintegral_mono_set Ioo_subset_Ioi_self

/-- `∫_0^{1-h} (1 - x)⁻¹ dx = log (1 / h)`. -/
private theorem lintegral_one_sub_inv {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∫⁻ x in Ioo 0 (1 - h), ENNReal.ofReal (1 - x)⁻¹ = ENNReal.ofReal (Real.log (1 / h)) := by
  rw [lintegral_Ioo_one_sub (fun t ↦ ENNReal.ofReal t⁻¹), ← integral_inv_of_pos hh one_pos,
    intervalIntegral.integral_of_le hh1, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc h 1) :=
      continuousOn_id.inv₀ fun t ht ↦ (hh.trans_le ht.1).ne'
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_nonneg.2 (hh.trans ht.1).le

/-- The integral over a disk in polar coordinates. -/
private theorem lintegral_ball_eq_polar {F : ℂ → ℝ≥0∞} (hF : Measurable F) (R : ℝ) :
    ∫⁻ w in ball (0 : ℂ) R, F w = ∫⁻ x in Ioo 0 R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal x * F (x * exp (θ * I)) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * F (p.1 * exp (p.2 * I)) := by
    fun_prop
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have e : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator F (Complex.polarCoord.symm p) =
        (Iio R ×ˢ univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * F (p.1 * exp (p.2 * I))) p := by
    rintro ⟨x, θ⟩ hp
    have hx : 0 < x := hp.1
    have hsymm : Complex.polarCoord.symm (x, θ) = x * exp (θ * I) := by
      rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]
    have hmem : (x : ℂ) * exp (θ * I) ∈ ball (0 : ℂ) R ↔ x < R := by
      rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hx.le]
    by_cases h : x < R
    · rw [hsymm, indicator_of_mem (hmem.2 h), indicator_of_mem (mk_mem_prod h (mem_univ _)),
        smul_eq_mul]
    · rw [hsymm, indicator_of_notMem (mt hmem.1 h), indicator_of_notMem
        (fun h' ↦ h (mem_prod.1 h').1),
        smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,
    setLIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ), polarCoord_target,
    prod_inter_prod, univ_inter, inter_comm, Ioi_inter_Iio, Measure.volume_eq_prod,
    setLIntegral_prod _ hm.aemeasurable]

/-- The integral of a radial function over a disk of radius at most `1`. -/
private theorem lintegral_ball_radial_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ}
    (hR : R ≤ 1) :
    ∫⁻ w in ball (0 : ℂ) R, g ‖w‖ ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ x in Ioo 0 R, g x := by
  rw [lintegral_ball_eq_polar (F := fun w ↦ g ‖w‖) (by fun_prop),
    ← lintegral_const_mul _ hg]
  refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
  have e : ∀ θ : ℝ, ‖(x : ℂ) * exp (θ * I)‖ = x := fun θ ↦ by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
  simp only [e]
  rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    mul_comm (ENNReal.ofReal (2 * Real.pi))]
  gcongr
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (hx.2.le.trans hR))

/-- Comparison of a sum over separated points with an integral. -/
theorem exists_sum_le_lintegral {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ f : ℂ → ℝ≥0∞, Measurable f → ∀ A : ℝ≥0∞,
      (∀ a ∈ F, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ A * f w) →
      ∑ a ∈ F, f a ≤ ENNReal.ofReal C * A *
        ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4), f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) := by
  refine ⟨256 / (Real.pi * δ ^ 2), by positivity, fun F hF s hs hFs f hf A hfA ↦ ?_⟩
  set W : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2)
  have hWm : Measurable W := by fun_prop
  set E : ℂ → Set ℂ := fun a ↦ ball a (δ / 4 * (1 - ‖a‖)) with hE
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.pi * δ ^ 2 / 256) with hc
  have ha1 : ∀ a ∈ F, ‖a‖ < 1 := fun a ha ↦ mem_ball_zero_iff.1 (hF.subset ha)
  have hsub : ∀ a ∈ F, ∀ w ∈ E a, w ∈ 𝔻 ∧ rho a w < δ / 2 ∧ 1 - ‖w‖ ≤ 2 * (1 - ‖a‖) := by
    intro a ha w hw
    have h1 := ha1 a ha
    rw [hE, mem_ball, dist_eq_norm] at hw
    have h2 : ‖w‖ ≤ ‖a‖ + ‖w - a‖ := norm_le_norm_add_norm_sub' w a
    have h3 : ‖a‖ ≤ ‖w‖ + ‖w - a‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_add_norm_sub' a w
    have h4 : ‖w‖ < 1 := by nlinarith
    have hwD : w ∈ 𝔻 := mem_ball_zero_iff.2 h4
    refine ⟨hwD, ?_, by nlinarith⟩
    have hD := one_sub_norm_le_norm_one_sub_mul_conj (ball_subset_closedBall hwD) a
    rw [rho, norm_div, div_lt_iff₀ (lt_of_lt_of_le (by linarith) hD), norm_sub_rev]
    nlinarith
  have key : ∀ a ∈ F, f a * c ≤ A * ∫⁻ w in E a, f w * W w := by
    intro a ha
    have h1 := ha1 a ha
    have : 0 < 1 - ‖a‖ := by linarith
    have hvol : volume (E a) = ENNReal.ofReal (Real.pi * (δ / 4 * (1 - ‖a‖)) ^ 2) := by
      rw [hE, Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), mul_comm,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul Real.pi_pos.le]
    have hcv : c = ENNReal.ofReal (1 / (16 * (1 - ‖a‖) ^ 2)) * volume (E a) := by
      rw [hvol, hc, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    calc f a * c = ∫⁻ _ in E a, f a * ENNReal.ofReal (1 / (16 * (1 - ‖a‖) ^ 2)) := by
          rw [setLIntegral_const, hcv, mul_assoc]
      _ ≤ ∫⁻ w in E a, A * (f w * W w) := by
          refine setLIntegral_mono (by fun_prop) fun w hw ↦ ?_
          obtain ⟨hwD, hrho, hw2⟩ := hsub a ha w hw
          rw [← mul_assoc]
          refine mul_le_mul' (hfA a ha w hwD hrho) (ENNReal.ofReal_le_ofReal ?_)
          have h2 := mem_ball_zero_iff.1 hwD
          have h3 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
          have h4 : 1 - ‖w‖ ^ 2 ≤ 4 * (1 - ‖a‖) := by nlinarith [norm_nonneg w]
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
      _ = A * ∫⁻ w in E a, f w * W w := lintegral_const_mul _ (hf.mul hWm)
  have hdisj : (F : Set ℂ).PairwiseDisjoint E := by
    intro a ha b hb hab
    refine disjoint_left.2 fun w hwa hwb ↦ ?_
    obtain ⟨hwD, hra, -⟩ := hsub a ha w hwa
    obtain ⟨-, hrb, -⟩ := hsub b hb w hwb
    have h1 := rho_le_add (hF.subset ha) (hF.subset hb) hwD
    rw [rho_comm w b] at h1
    linarith [hF.separated a ha b hb hab]
  have hball : ⋃ a ∈ F, E a ⊆ ball (0 : ℂ) (1 - (1 - s) / 4) := by
    refine iUnion₂_subset fun a ha w hw ↦ ?_
    obtain ⟨hwD, hr, -⟩ := hsub a ha w hw
    have h1 := one_sub_norm_le_three_mul (hF.subset ha) hwD (by linarith)
    rw [mem_ball_zero_iff]
    linarith [hFs a ha, hs.2]
  have hsum : (∑ a ∈ F, f a) * c ≤ A * ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4), f w * W w := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum key).trans ?_
    rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    gcongr
  have hc1 : c * ENNReal.ofReal (256 / (Real.pi * δ ^ 2)) = 1 := by
    rw [hc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  calc ∑ a ∈ F, f a
      = (∑ a ∈ F, f a) * c * ENNReal.ofReal (256 / (Real.pi * δ ^ 2)) := by
        rw [mul_assoc, hc1, mul_one]
    _ ≤ (A * ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4), f w * W w) *
          ENNReal.ofReal (256 / (Real.pi * δ ^ 2)) := by gcongr
    _ = _ := by ring

/-- `|1 - x e^{iθ}| ≥ (1 - x + |θ|) / 8` for `0 ≤ x < 1` and `|θ| ≤ π`. -/
private theorem le_norm_one_sub_mul_exp {x θ : ℝ} (hx : x ∈ Ico (0 : ℝ) 1)
    (hθ : |θ| ≤ Real.pi) : (1 - x + |θ|) / 8 ≤ ‖1 - (x : ℂ) * exp (θ * I)‖ := by
  obtain ⟨hx0, hx1⟩ := hx
  rcases le_total x (1 / 2) with h | h
  · have h1 := norm_sub_norm_le (1 : ℂ) ((x : ℂ) * exp (θ * I))
    rw [norm_one, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hx0] at h1
    linarith [Real.pi_lt_d2]
  · have hsq : ‖1 - (x : ℂ) * exp (θ * I)‖ ^ 2 = (1 - x) ^ 2 + 4 * x * Real.sin (θ / 2) ^ 2 := by
      have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
        have := Real.cos_two_mul' (θ / 2)
        rw [mul_div_cancel₀ θ two_ne_zero, Real.cos_sq'] at this
        linarith
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, one_re, mul_re, ofReal_re, exp_ofReal_mul_I_re, ofReal_im,
        exp_ofReal_mul_I_im, zero_mul, sub_zero, sub_im, one_im, mul_im, add_zero, zero_sub]
      linear_combination x ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * x * hc
    have hsin : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
      have := Real.mul_abs_le_abs_sin (x := θ / 2) (by
        rw [abs_div, abs_two]
        linarith)
      rw [abs_div, abs_two] at this
      exact le_of_eq_of_le (by ring) this
    have hsin2 : θ ^ 2 / 16 ≤ Real.sin (θ / 2) ^ 2 := by
      have h1 : |θ| / 4 ≤ |θ| / Real.pi :=
        div_le_div_of_nonneg_left (abs_nonneg θ) Real.pi_pos Real.pi_le_four
      have h2 := pow_le_pow_left₀ (by positivity) (h1.trans hsin) 2
      rw [div_pow, sq_abs, sq_abs] at h2
      linarith
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hsq]
    have h1 : θ ^ 2 / 8 ≤ 4 * x * Real.sin (θ / 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (θ / 2))]
    nlinarith [sq_abs θ, sq_nonneg (1 - x - |θ|), abs_nonneg θ]

/-- `∫_{-π}^{π} (u + |θ|)^{-3/2} dθ ≤ 4 u^{-1/2}`. -/
private theorem lintegral_add_abs_rpow_le {u : ℝ} (hu : 0 < u) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((u + |θ|) ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (4 * u ^ (-(1 / 2) : ℝ)) := by
  set g : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal ((u + |θ|) ^ (-(3 / 2) : ℝ)) with hg
  have hpos : ∫⁻ θ in Ioi (0 : ℝ), g θ = ENNReal.ofReal (2 * u ^ (-(1 / 2) : ℝ)) := by
    have e := (measurePreserving_add_left (volume : Measure ℝ) u).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft u).measurableEmbedding
      (fun t ↦ ENNReal.ofReal (t ^ (-(3 / 2) : ℝ))) (Ioi u)
    rw [preimage_const_add_Ioi, sub_self,
      TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hu] at e
    rw [setLIntegral_congr_fun (g := fun θ ↦ ENNReal.ofReal ((u + θ) ^ (-(3 / 2) : ℝ)))
      measurableSet_Ioi (fun θ hθ ↦ by simp only [hg, abs_of_pos (mem_Ioi.1 hθ)]), e,
      show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num]
    congr 1
    ring
  have hneg : ∫⁻ θ in Iic (0 : ℝ), g θ = ∫⁻ θ in Ioi (0 : ℝ), g θ := by
    have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Ici 0)
    rw [show Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 by simp,
      setLIntegral_congr Ioi_ae_eq_Ici.symm] at e
    simpa only [hg, abs_neg] using e
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    lintegral_union measurableSet_Ioi (Iic_disjoint_Ioi le_rfl), hneg, hpos,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The angular integral: `∫ |1 - x e^{iθ}|^{-3/2} dθ ≲ (1 - x)^{-1/2}`. -/
theorem exists_integral_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) 1,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖1 - (x : ℂ) * exp (θ * I)‖ ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (C * (1 - x) ^ (-(1 / 2) : ℝ)) := by
  set K : ℝ := (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * K, by positivity, fun x hx ↦ ?_⟩
  have hu : 0 < 1 - x := by linarith [hx.2]
  calc _ ≤ ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal K * ENNReal.ofReal ((1 - x + |θ|) ^ (-(3 / 2) : ℝ)) := by
        refine setLIntegral_mono (by fun_prop) fun θ hθ ↦ ?_
        rw [← ENNReal.ofReal_mul hK0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := le_norm_one_sub_mul_exp hx (abs_le.2 ⟨hθ.1.le, hθ.2.le⟩)
        have h2 : 0 < 1 - x + |θ| := by positivity
        rw [hK, ← Real.mul_rpow (by norm_num) h2.le, one_div_mul_eq_div]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    _ ≤ ENNReal.ofReal K * ENNReal.ofReal (4 * (1 - x) ^ (-(1 / 2) : ℝ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exact lintegral_add_abs_rpow_le hu
    _ = ENNReal.ofReal (4 * K * (1 - x) ^ (-(1 / 2) : ℝ)) := by
        rw [← ENNReal.ofReal_mul hK0.le]
        congr 1
        ring

/-- The integrand of `lintegral_weight_le` in polar coordinates, with the Jacobian `‖w‖`. -/
private theorem weight_pointwise_le {z w : ℂ} (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    ‖w‖ * ((1 - rho w z ^ 2) ^ (3 / 4 : ℝ) * (1 / (1 - ‖w‖ ^ 2) ^ 2)) ≤
      (1 - ‖z‖) ^ (3 / 4 : ℝ) * 2 * (1 - ‖w‖) ^ (-(5 / 4) : ℝ) *
        ‖1 - z * conj w‖ ^ (-(3 / 2) : ℝ) := by
  have hz1 := mem_ball_zero_iff.1 hz
  have hw1 := mem_ball_zero_iff.1 hw
  have ht0 : 0 < 1 - ‖z‖ := sub_pos.2 hz1
  set x : ℝ := ‖w‖ with hx
  set d : ℝ := ‖1 - z * conj w‖ with hd
  have hx0 : 0 ≤ x := norm_nonneg w
  have hd0 : 0 < d := (sub_pos.2 hw1).trans_le
    (one_sub_norm_le_norm_one_sub_mul_conj (ball_subset_closedBall hz) w)
  have hX : 0 < 1 - x ^ 2 := by nlinarith
  have hZ : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hval : (1 - rho w z ^ 2) ^ (3 / 4 : ℝ) * (1 / (1 - x ^ 2) ^ 2) =
      (1 - ‖z‖ ^ 2) ^ (3 / 4 : ℝ) * (1 - x ^ 2) ^ (-(5 / 4) : ℝ) * d ^ (-(3 / 2) : ℝ) := by
    have hsq : (d ^ 2) ^ (3 / 4 : ℝ) = d ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
      norm_num
    have hX2 : (1 - x ^ 2) ^ (-(5 / 4) : ℝ) = (1 - x ^ 2) ^ (3 / 4 : ℝ) / (1 - x ^ 2) ^ 2 := by
      rw [← Real.rpow_natCast (1 - x ^ 2) 2, ← Real.rpow_sub hX]
      norm_num
    rw [one_sub_rho_sq hw hz, ← hx, ← hd, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hX.le hZ.le, hsq, hX2, Real.rpow_neg hd0.le]
    ring
  have h1 : (1 - ‖z‖ ^ 2) ^ (3 / 4 : ℝ) ≤ (1 - ‖z‖) ^ (3 / 4 : ℝ) * 2 := by
    have h2 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
    refine (Real.rpow_le_rpow hZ.le h2 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) ht0.le, mul_comm]
    gcongr
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have h3 : (1 - x ^ 2) ^ (-(5 / 4) : ℝ) ≤ (1 - x) ^ (-(5 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by norm_num)
  rw [hval]
  refine (mul_le_of_le_one_left (by positivity) hw1.le).trans ?_
  gcongr

/-- The integral of `(1 - ρ(w, z)²)^{3/4}` over `|w| < 1 - h` with respect to the invariant
measure, in terms of a constant `C` for the angular integral. -/
private theorem lintegral_weight_le {C : ℝ} (hC : 0 ≤ C)
    (hang : ∀ x ∈ Ico (0 : ℝ) 1, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (‖1 - (x : ℂ) * exp (θ * I)‖ ^ (-(3 / 2) : ℝ)) ≤
      ENNReal.ofReal (C * (1 - x) ^ (-(1 / 2) : ℝ)))
    {z : ℂ} (hz : z ∈ 𝔻) {h : ℝ} (hh : 0 < h) :
    ∫⁻ w in ball (0 : ℂ) (1 - h), ENNReal.ofReal ((1 - rho w z ^ 2) ^ (3 / 4 : ℝ)) *
        ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * C * (8 * (1 - ‖z‖) ^ (1 / 4 : ℝ) * h ^ (-(1 / 4) : ℝ))) := by
  have hz1 := mem_ball_zero_iff.1 hz
  set t : ℝ := 1 - ‖z‖
  have ht0 : 0 < t := sub_pos.2 hz1
  set F : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 - rho w z ^ 2) ^ (3 / 4 : ℝ)) *
    ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) with hF
  have hFm : Measurable F := by
    unfold F rho
    fun_prop
  -- rotate so that the pole lies on the positive axis
  obtain ⟨c, hc⟩ : ∃ c : Circle, z = (c : ℂ) * (‖z‖ : ℂ) :=
    ⟨Circle.exp z.arg, by rw [Circle.coe_exp, mul_comm, norm_mul_exp_arg_mul_I]⟩
  have hrot : ∫⁻ w in ball (0 : ℂ) (1 - h), F w =
      ∫⁻ w in ball (0 : ℂ) (1 - h), F (rotation c w) := by
    have e := (rotation c).measurePreserving.setLIntegral_comp_preimage_emb
      (rotation c).toHomeomorph.measurableEmbedding F (ball 0 (1 - h))
    rw [LinearIsometryEquiv.preimage_ball, map_zero] at e
    exact e.symm
  set K : ℝ → ℝ := fun x ↦ (t ^ (3 / 4 : ℝ) * 2) * (1 - x) ^ (-(5 / 4) : ℝ) with hK
  have hpt : ∀ x ∈ Ioo 0 (1 - h), ∀ θ : ℝ,
      ENNReal.ofReal x * F (rotation c (x * exp (θ * I))) ≤
        ENNReal.ofReal (K x) *
          ENNReal.ofReal (‖1 - ((x * ‖z‖ : ℝ) : ℂ) * exp (θ * I)‖ ^ (-(3 / 2) : ℝ)) := by
    intro x hx θ
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    set w : ℂ := rotation c (x * exp (θ * I)) with hw
    have hnw : ‖w‖ = x := by
      rw [hw, LinearIsometryEquiv.norm_map, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have hwD : w ∈ 𝔻 := mem_ball_zero_iff.2 (hnw ▸ hx1)
    have hden : ‖1 - z * conj w‖ = ‖1 - ((x * ‖z‖ : ℝ) : ℂ) * exp (θ * I)‖ := by
      have hcc : (c : ℂ) * conj (c : ℂ) = 1 := by
        rw [mul_conj, Circle.normSq_coe, ofReal_one]
      have e : 1 - z * conj w = conj (1 - ((x * ‖z‖ : ℝ) : ℂ) * exp (θ * I)) := by
        have e1 : z * conj w = (‖z‖ : ℂ) * conj ((x : ℂ) * exp (θ * I)) := by
          rw [hw, rotation_apply, map_mul]
          nth_rw 1 [hc]
          linear_combination (‖z‖ : ℂ) * conj ((x : ℂ) * exp (θ * I)) * hcc
        rw [e1]
        simp only [map_sub, map_one, map_mul, conj_ofReal, ofReal_mul]
        ring
      rw [e, RCLike.norm_conj]
    have hbound := weight_pointwise_le hz hwD
    rw [hnw, hden] at hbound
    have hr : 0 ≤ 1 - rho w z ^ 2 := (sub_pos.2 (rho_sq_lt_one hwD hz)).le
    have hK0 : 0 ≤ K x := mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    rw [hF]
    dsimp only
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr _), ← ENNReal.ofReal_mul hx0.le,
      ← ENNReal.ofReal_mul hK0]
    rw [hnw]
    exact ENNReal.ofReal_le_ofReal hbound
  have hinner : ∀ x ∈ Ioo 0 (1 - h),
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal x * F (rotation c (x * exp (θ * I))) ≤
        ENNReal.ofReal (t ^ (3 / 4 : ℝ) * 2 * (C * t ^ (-(1 / 2) : ℝ))) *
          ENNReal.ofReal ((1 - x) ^ (-(5 / 4) : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    have hxz : x * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hx1.le
    refine (setLIntegral_mono (by fun_prop) fun θ _ ↦ hpt x hx θ).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hang (x * ‖z‖)
      ⟨mul_nonneg hx0.le (norm_nonneg z), hxz.trans_lt hz1⟩) _).trans ?_
    have h1 : (1 - x * ‖z‖) ^ (-(1 / 2) : ℝ) ≤ t ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ht0 (sub_le_sub_left hxz 1) (by norm_num)
    have hx2 : 0 ≤ (1 - x) ^ (-(5 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
    have hK0 : 0 ≤ K x := mul_nonneg (by positivity) hx2
    rw [← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc K x * (C * (1 - x * ‖z‖) ^ (-(1 / 2) : ℝ)) ≤ K x * (C * t ^ (-(1 / 2) : ℝ)) := by gcongr
      _ = _ := by rw [hK]; ring
  rw [hrot, lintegral_ball_eq_polar (F := fun w ↦ F (rotation c w))
    (hFm.comp (rotation c).continuous.measurable)]
  refine (setLIntegral_mono (by fun_prop) hinner).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_one_sub_rpow_le (by norm_num) hh) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : t ^ (3 / 4 : ℝ) * t ^ (-(1 / 2) : ℝ) = t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ht0]
    norm_num
  have e2 : -h ^ (-(5 / 4) + 1 : ℝ) / (-(5 / 4) + 1) = 4 * h ^ (-(1 / 4) : ℝ) := by
    rw [show (-(5 / 4) + 1 : ℝ) = -(1 / 4) by norm_num]
    ring
  rw [e2, show t ^ (3 / 4 : ℝ) * 2 * (C * t ^ (-(1 / 2) : ℝ)) * (4 * h ^ (-(1 / 4) : ℝ)) =
      C * (8 * (t ^ (3 / 4 : ℝ) * t ^ (-(1 / 2) : ℝ)) * h ^ (-(1 / 4) : ℝ)) by ring, e1]
  have hp : 0 ≤ C * (8 * t ^ (1 / 4 : ℝ) * h ^ (-(1 / 4) : ℝ)) := by positivity
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  exact (le_mul_of_one_le_left hp hpi).trans_eq (by ring)

/-- The main estimate: for `|a| ≤ s`,
`∑ (1 - ρ(a, z)²)^{3/4} ≲ ((1 - |z|) / (1 - s))^{1/4}`, for every `z ∈ 𝔻`. -/
theorem exists_sum_rpow_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) ≤ C * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_sum_le_lintegral hδ hδ1
  obtain ⟨C₂, hC₂, hang⟩ := exists_integral_rpow_le
  refine ⟨C₁ * 54 * (2 * Real.pi * C₂ * 32), by positivity, fun F hF s hs hFs z hz ↦ ?_⟩
  set f : ℂ → ℝ≥0∞ :=
    (𝔻).indicator fun w ↦ ENNReal.ofReal ((1 - rho w z ^ 2) ^ (3 / 4 : ℝ)) with hf
  have hfm : Measurable f := by
    refine Measurable.indicator ?_ measurableSet_ball
    unfold rho
    fun_prop
  have hz1 := mem_ball_zero_iff.1 hz
  have hnn : ∀ w ∈ 𝔻, 0 ≤ 1 - rho w z ^ 2 := fun w hw ↦ (sub_pos.2 (rho_sq_lt_one hw hz)).le
  have hcond : ∀ a ∈ F, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ ENNReal.ofReal 54 * f w := by
    intro a ha w hw h
    have haD : a ∈ 𝔻 := hF.subset ha
    rw [hf, indicator_of_mem haD, indicator_of_mem hw, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) ≤ (54 * (1 - rho w z ^ 2)) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (hnn a haD) (one_sub_rho_sq_le haD hw hz (by linarith)) (by norm_num)
      _ = 54 ^ (3 / 4 : ℝ) * (1 - rho w z ^ 2) ^ (3 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (hnn w hw)
      _ ≤ 54 * (1 - rho w z ^ 2) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hnn w hw) _)
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hsum := hcomp F hF s hs hFs f hfm _ hcond
  set h : ℝ := (1 - s) / 4 with hh
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hh0 : 0 < h := by positivity
  have hint := lintegral_weight_le hC₂.le hang hz hh0
  have hle : ∫⁻ w in ball (0 : ℂ) (1 - h), f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi * C₂ * 32 * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ)) := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_))
      (hint.trans (ENNReal.ofReal_le_ofReal ?_))
    · have hwD : w ∈ 𝔻 := ball_subset_ball (by linarith) hw
      simp only [hf, indicator_of_mem hwD]
    · have ht : 0 ≤ 1 - ‖z‖ := by linarith
      have h1 : h ^ (-(1 / 4) : ℝ) ≤ 4 * (1 - s) ^ (-(1 / 4) : ℝ) := by
        rw [hh, div_eq_inv_mul, Real.mul_rpow (by norm_num) hs1.le, Real.inv_rpow (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
        gcongr
        exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      have h2 : ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ) =
          (1 - ‖z‖) ^ (1 / 4 : ℝ) * (1 - s) ^ (-(1 / 4) : ℝ) := by
        rw [Real.div_rpow ht hs1.le, Real.rpow_neg hs1.le, div_eq_mul_inv]
      rw [h2]
      calc 2 * Real.pi * C₂ * (8 * (1 - ‖z‖) ^ (1 / 4 : ℝ) * h ^ (-(1 / 4) : ℝ))
          ≤ 2 * Real.pi * C₂ * (8 * (1 - ‖z‖) ^ (1 / 4 : ℝ) *
              (4 * (1 - s) ^ (-(1 / 4) : ℝ))) := by gcongr
        _ = _ := by ring
  have hfin : ∑ a ∈ F, f a =
      ENNReal.ofReal (∑ a ∈ F, (1 - rho a z ^ 2) ^ (3 / 4 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a ha ↦ Real.rpow_nonneg (hnn a (hF.subset ha)) _]
    exact Finset.sum_congr rfl fun a ha ↦ by
      have haD : a ∈ 𝔻 := hF.subset ha
      rw [hf, indicator_of_mem haD]
  rw [hfin] at hsum
  have hfinal := hsum.trans (mul_le_mul_right hle _)
  rw [← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul (by positivity)] at hfinal
  have : 0 ≤ (1 - ‖z‖) / (1 - s) := div_nonneg (by linarith) hs1.le
  refine le_of_le_of_eq ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal) ?_
  ring

/-- `∑ (1 - ρ(a, z)²)² ≲ 1`, for every `z ∈ 𝔻`. -/
theorem exists_sum_sq_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ z ∈ 𝔻,
      ∑ a ∈ F, (1 - rho a z ^ 2) ^ 2 ≤ C := by
  obtain ⟨C, hC, hcomp⟩ := exists_sum_le_lintegral hδ hδ1
  refine ⟨C * 36 * Real.pi, by positivity, fun F hF z hz ↦ ?_⟩
  set G := F.image (mob z) with hG
  have hGsep : SepBy δ (G : Set ℂ) := by
    rw [hG, Finset.coe_image]
    exact hF.image_mob hz
  have hGsum : ∑ a ∈ F, (1 - rho a z ^ 2) ^ 2 = ∑ b ∈ G, (1 - ‖b‖ ^ 2) ^ 2 := by
    rw [hG, Finset.sum_image ((mob_injOn hz).mono hF.subset)]
    simp only [norm_mob']
  obtain ⟨s, hs, hGs⟩ : ∃ s ∈ Ico (0 : ℝ) 1, ∀ b ∈ G, ‖b‖ ≤ s := by
    rcases G.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp, by simp [h]⟩
    · obtain ⟨m, hm, hmax⟩ := G.exists_max_image (‖·‖) h
      exact ⟨‖m‖, ⟨norm_nonneg m, mem_ball_zero_iff.1 (hGsep.subset hm)⟩, hmax⟩
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ 2) with hf
  have hfm : Measurable f := by fun_prop
  have hcond : ∀ a ∈ G, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ ENNReal.ofReal 36 * f w := by
    intro a ha w hw h
    have haD : a ∈ 𝔻 := hGsep.subset ha
    have h1 := one_sub_norm_sq_le_six_mul haD hw (by linarith)
    have h2 : 0 ≤ 1 - ‖a‖ ^ 2 := by
      nlinarith [norm_nonneg a, mem_ball_zero_iff.1 haD]
    rw [hf]
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (pow_le_pow_left₀ h2 h1 2).trans_eq (by ring)
  have hsum := hcomp G hGsep s hs hGs f hfm _ hcond
  have hint : ∫⁻ w in ball (0 : ℂ) (1 - (1 - s) / 4),
      f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) ≤ ENNReal.ofReal Real.pi := by
    have hsub : ball (0 : ℂ) (1 - (1 - s) / 4) ⊆ 𝔻 := ball_subset_ball (by linarith [hs.2])
    calc _ ≤ ∫⁻ _ in ball (0 : ℂ) (1 - (1 - s) / 4), 1 := by
          refine setLIntegral_mono measurable_const fun w hw ↦ ?_
          have h1 := mem_ball_zero_iff.1 (hsub hw)
          have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
          rw [hf]
          dsimp only
          rw [← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
            ENNReal.ofReal_one]
      _ ≤ volume (𝔻) := by
          rw [setLIntegral_one]
          exact measure_mono hsub
      _ = ENNReal.ofReal Real.pi := by
          rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hfin : ∑ b ∈ G, f b = ENNReal.ofReal (∑ b ∈ G, (1 - ‖b‖ ^ 2) ^ 2) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _).symm
  rw [hfin] at hsum
  have hfinal := hsum.trans (mul_le_mul_right hint _)
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)] at hfinal
  rw [hGsum]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal

/-- `∑_{|a| ≤ s} (1 - |a|) ≲ 1 + log (1 / (1 - s))`. -/
theorem exists_sum_one_sub_norm_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∑ a ∈ F, (1 - ‖a‖) ≤ C * (1 + Real.log (1 / (1 - s))) := by
  obtain ⟨C, hC, hcomp⟩ := exists_sum_le_lintegral hδ hδ1
  refine ⟨C * 6 * (2 * Real.pi) * 4, by positivity, fun F hF s hs hFs ↦ ?_⟩
  set f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal (1 - ‖w‖ ^ 2) with hf
  have hfm : Measurable f := by fun_prop
  have hcond : ∀ a ∈ F, ∀ w ∈ 𝔻, rho a w < δ / 2 → f a ≤ ENNReal.ofReal 6 * f w := by
    intro a ha w hw h
    have h1 := one_sub_norm_sq_le_six_mul (hF.subset ha) hw (by linarith)
    rw [hf]
    dsimp only
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h1
  have hsum := hcomp F hF s hs hFs f hfm _ hcond
  set h : ℝ := (1 - s) / 4 with hh
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by linarith [hs.1]
  have hint : ∫⁻ w in ball (0 : ℂ) (1 - h), f w * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (Real.log (1 / h)) := by
    refine (lintegral_ball_radial_le
      (g := fun x ↦ ENNReal.ofReal (1 - x ^ 2) * ENNReal.ofReal (1 / (1 - x ^ 2) ^ 2))
      (by fun_prop) (by linarith)).trans ?_
    rw [← lintegral_one_sub_inv hh0 hh1]
    gcongr ENNReal.ofReal (2 * Real.pi) * ?_
    refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    have h2 : 0 < 1 - x ^ 2 := by nlinarith
    rw [← ENNReal.ofReal_mul h2.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (1 - x ^ 2) * (1 / (1 - x ^ 2) ^ 2) = (1 - x ^ 2)⁻¹ := by field_simp
    rw [e]
    exact inv_anti₀ (by linarith) (by nlinarith)
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg (one_le_one_div hh0 hh1)
  have hfin : ENNReal.ofReal (∑ a ∈ F, (1 - ‖a‖)) ≤ ∑ a ∈ F, f a := by
    have h1 : ∀ a ∈ F, 0 ≤ 1 - ‖a‖ := fun a ha ↦ by
      linarith [mem_ball_zero_iff.1 (hF.subset ha)]
    rw [ENNReal.ofReal_sum_of_nonneg h1]
    refine Finset.sum_le_sum fun a ha ↦ ENNReal.ofReal_le_ofReal ?_
    nlinarith [norm_nonneg a, h1 a ha]
  have hfinal := hfin.trans (hsum.trans (mul_le_mul_right hint _))
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hfinal
  have hL := log_one_div_one_sub_nonneg hs
  have h4 : Real.log (1 / h) ≤ 4 * (1 + Real.log (1 / (1 - s))) := by
    have e : 1 / h = 4 * (1 / (1 - s)) := by
      rw [hh]
      field_simp
    have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    rw [e, Real.log_mul (by norm_num) (by positivity)]
    linarith
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal).trans ?_
  calc C * 6 * (2 * Real.pi * Real.log (1 / h))
      ≤ C * 6 * (2 * Real.pi * (4 * (1 + Real.log (1 / (1 - s))))) := by gcongr
    _ = _ := by ring

/-- A `δ`-separated set has at most `C / (1 - s)` points in the disk `|a| ≤ s`. -/
theorem exists_card_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → (F.card : ℝ) ≤ C / (1 - s) := by
  obtain ⟨C, hC, hcomp⟩ := exists_sum_le_lintegral hδ hδ1
  refine ⟨C * (2 * Real.pi) * 4, by positivity, fun F hF s hs hFs ↦ ?_⟩
  have hsum := hcomp F hF s hs hFs (fun _ ↦ 1) measurable_const 1 (by simp)
  set h : ℝ := (1 - s) / 4 with hh
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have hh0 : 0 < h := by positivity
  have hint : ∫⁻ w in ball (0 : ℂ) (1 - h), 1 * ENNReal.ofReal (1 / (1 - ‖w‖ ^ 2) ^ 2) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (1 / h) := by
    simp only [one_mul]
    refine (lintegral_ball_radial_le (g := fun x ↦ ENNReal.ofReal (1 / (1 - x ^ 2) ^ 2))
      (by fun_prop) (by linarith)).trans ?_
    gcongr ENNReal.ofReal (2 * Real.pi) * ?_
    have h1 : ∫⁻ x in Ioo 0 (1 - h), ENNReal.ofReal ((1 - x) ^ (-2 : ℝ)) ≤
        ENNReal.ofReal (1 / h) := by
      refine (lintegral_one_sub_rpow_le (by norm_num) hh0).trans_eq ?_
      rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      congr 1
      ring
    refine le_trans (setLIntegral_mono (by fun_prop) fun x hx ↦ ?_) h1
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := by linarith [hx.2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
    exact inv_anti₀ (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by nlinarith) 2)
  have hfinal := hsum.trans (mul_le_mul_right hint _)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le] at hfinal
  refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfinal).trans_eq ?_
  rw [hh]
  field_simp

/-- The tail estimate: the points `a` with `|a| ≤ s` and `ρ(a, z) ≥ R` contribute a bounded amount
to `∑ (1 - ρ(a, z)²)` as soon as `1 - R ≤ (1 - s) / (1 - |z|)`. -/
theorem exists_sum_tail_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Finset ℂ, SepBy δ (F : Set ℂ) → ∀ s ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ F, ‖a‖ ≤ s) → ∀ z ∈ 𝔻, ∀ R ∈ Icc (0 : ℝ) 1, 1 - R ≤ (1 - s) / (1 - ‖z‖) →
      (∀ a ∈ F, R ≤ rho a z) → ∑ a ∈ F, (1 - rho a z ^ 2) ≤ C := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_rpow_le hδ hδ1
  refine ⟨2 * C, by positivity, fun F hF s hs hFs z hz R hR hRs hFR ↦ ?_⟩
  have hz1 := mem_ball_zero_iff.1 hz
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have ht : 0 < 1 - ‖z‖ := by linarith
  have hR1 : 0 ≤ 1 - R := by linarith [hR.2]
  have hpt : ∀ a ∈ F, 1 - rho a z ^ 2 ≤
      (2 * (1 - R)) ^ (1 / 4 : ℝ) * (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) := by
    intro a ha
    have h1 := rho_lt_one (hF.subset ha) hz
    have h2 : 0 < 1 - rho a z ^ 2 := sub_pos.2 (rho_sq_lt_one (hF.subset ha) hz)
    have h3 : 1 - rho a z ^ 2 ≤ 2 * (1 - R) := by nlinarith [hFR a ha]
    calc 1 - rho a z ^ 2
        = (1 - rho a z ^ 2) ^ (1 / 4 : ℝ) * (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add h2]
          norm_num
      _ ≤ _ := by
          gcongr
  have hprod : (2 * (1 - R)) ^ (1 / 4 : ℝ) * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ) ≤ 2 := by
    rw [← Real.mul_rpow (by positivity) (div_nonneg ht.le hs1.le)]
    have h1 : 2 * (1 - R) * ((1 - ‖z‖) / (1 - s)) ≤ 2 := by
      rw [le_div_iff₀ ht] at hRs
      rw [← mul_div_assoc, div_le_iff₀ hs1]
      nlinarith
    refine (Real.rpow_le_rpow (mul_nonneg (by positivity) (div_nonneg ht.le hs1.le)) h1
      (by norm_num)).trans ?_
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  calc ∑ a ∈ F, (1 - rho a z ^ 2)
      ≤ ∑ a ∈ F, (2 * (1 - R)) ^ (1 / 4 : ℝ) * (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) :=
        Finset.sum_le_sum hpt
    _ = (2 * (1 - R)) ^ (1 / 4 : ℝ) * ∑ a ∈ F, (1 - rho a z ^ 2) ^ (3 / 4 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * (1 - R)) ^ (1 / 4 : ℝ) * (C * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact hsum F hF s hs hFs z hz
    _ = C * ((2 * (1 - R)) ^ (1 / 4 : ℝ) * ((1 - ‖z‖) / (1 - s)) ^ (1 / 4 : ℝ)) := by ring
    _ ≤ C * 2 := by gcongr
    _ = 2 * C := mul_comm _ _

/-- **Lemma 5.1** (p. 915). Let `B` be the finite Blaschke product with zeros `a ∈ Λ`, `|a| < r`.
Then `|B(z)| ≥ C` if `|z| > r` and `ρ(z, Λ) > ε`, with `C > 0` depending only on `Λ` and `ε`. -/
theorem lemma5_1 {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r < 1 → ∀ z ∈ 𝔻, r < ‖z‖ → (∀ a ∈ Λ, ε < rho z a) →
      C ≤ ‖∏ᶠ a ∈ {a | a ∈ Λ ∧ ‖a‖ < r}, (z - a) / (1 - conj a * z)‖ := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨C, -, htail⟩ := exists_sum_tail_le hδ hδ1
  refine ⟨Real.exp (-(C / ε)), Real.exp_pos _, fun r hr hr1 z hz hrz hfar ↦ ?_⟩
  have hfin : {a | a ∈ Λ ∧ ‖a‖ < r}.Finite :=
    (hΛ.finite_inter_closedBall hr1).subset fun a ha ↦
      ⟨ha.1, mem_closedBall_zero_iff.2 ha.2.le⟩
  set F := hfin.toFinset with hF
  have hmem : ∀ a ∈ F, a ∈ Λ ∧ ‖a‖ < r := fun a ha ↦ hfin.mem_toFinset.1 ha
  have hfac : ∀ a ∈ F, ‖(z - a) / (1 - conj a * z)‖ = rho a z := fun a _ ↦ by
    rw [rho_comm, rho, norm_div, norm_div]
    congr 1
    rw [← RCLike.norm_conj (1 - a * conj z), map_sub, map_one, map_mul, conj_conj]
  have hpos : ∀ a ∈ F, ε < rho a z := fun a ha ↦ rho_comm z a ▸ hfar a (hmem a ha).1
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin, ← hF, norm_prod, Finset.prod_congr rfl hfac]
  have hprod : ∏ a ∈ F, rho a z = Real.exp (-∑ a ∈ F, green a z) := by
    simp only [green, Finset.sum_neg_distrib, neg_neg]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun a ha ↦ (Real.exp_log (hε.trans (hpos a ha))).symm
  rw [hprod, Real.exp_le_exp, neg_le_neg_iff]
  have hFsep : SepBy δ (F : Set ℂ) := hsep.mono fun a ha ↦ (hmem a ha).1
  have hsum : ∑ a ∈ F, (1 - rho a z ^ 2) ≤ C := by
    refine htail F hFsep r ⟨hr.le, hr1⟩ (fun a ha ↦ (hmem a ha).2.le) z hz 0
      ⟨le_rfl, zero_le_one⟩ ?_ fun a _ ↦ rho_nonneg a z
    rw [sub_zero, one_le_div (by linarith [mem_ball_zero_iff.1 hz])]
    linarith
  calc ∑ a ∈ F, green a z ≤ ∑ a ∈ F, (1 - rho a z ^ 2) / ε :=
        Finset.sum_le_sum fun a ha ↦
          green_le_of_le_rho (hFsep.subset ha) hz hε (hpos a ha).le
    _ = (∑ a ∈ F, (1 - rho a z ^ 2)) / ε := by rw [Finset.sum_div]
    _ ≤ C / ε := by gcongr

end HMD

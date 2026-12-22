/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Majorant
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# The lower bound `c_H(Z) ≤ M(Z)` and Carleson's theorem

The lower bound is the duality argument of Carleson for a single test function, carried out in the
unit disc by the residue theorem. With `M(Z) ≤ 2 e c_H(Z)` it gives Carleson's interpolation
theorem, with the explicit bound of the paper in terms of `δ(Z)`.

## Implementation notes

The residue computation is done on the unit circle itself, where `|B| = 1`, for the dilates
`f (t z)`, `t < 1`; then `t → 1`. No limit of `min |B|` on smaller circles is needed. -/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

/-- The Blaschke factor `(z - a) / (1 - ā z)` has modulus one on the unit circle. -/
private lemma norm_blaschke_circle {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z - a) / (1 - conj a * z)‖ = 1 := by
  rw [← TauCeti.blaschkeFactor_of_norm_lt_one ha, TauCeti.norm_blaschkeFactor_eq_one ha.le hz]

/-- The residue estimate on the unit circle: if `q = h + ∑ r_j / (z - a_j)` there, with `h`
holomorphic in the disc and `‖q‖ ≤ C`, then `‖∑ r_j‖ ≤ C`. -/
private lemma norm_sum_le_of_eqOn_sphere {κ : Type*} (S : Finset κ) {a r : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) {h q : ℂ → ℂ} {C : ℝ}
    (hhd : DiffContOnCl ℂ h (Metric.ball 0 1)) (hhc : ContinuousOn h (Metric.sphere 0 1))
    (hdec : EqOn q (fun z ↦ h z + ∑ j ∈ S, r j * (z - a j)⁻¹) (Metric.sphere 0 1))
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖q z‖ ≤ C) : ‖∑ j ∈ S, r j‖ ≤ C := by
  have hne : ∀ j ∈ S, ∀ z ∈ Metric.sphere (0 : ℂ) 1, z - a j ≠ 0 := fun j hj z hz h ↦
    (ha j hj).ne (sub_eq_zero.1 h ▸ mem_sphere_zero_iff_norm.1 hz)
  have hic : ∀ j ∈ S, ContinuousOn (fun z ↦ r j * (z - a j)⁻¹) (Metric.sphere 0 1) :=
    fun j hj ↦ continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ (hne j hj))
  have hint : (∮ z in C(0, 1), q z) = 2 * Real.pi * I * ∑ j ∈ S, r j := by
    rw [circleIntegral.integral_congr zero_le_one hdec,
      circleIntegral.integral_add (hhc.circleIntegrable zero_le_one)
        ((continuousOn_finsetSum S hic).circleIntegrable zero_le_one),
      (hhd.circleIntegral_eq_zero zero_le_one), zero_add,
      circleIntegral.integral_fun_sum fun j hj ↦ (hic j hj).circleIntegrable zero_le_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_zero_iff.2 (ha j hj)), mul_comm]
  have hbound := circleIntegral.norm_integral_le_of_norm_le_const (c := 0) (R := 1) (C := C)
    (f := q) zero_le_one hC
  have h2pi : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hint, norm_mul, h2pi, mul_one] at hbound
  exact le_of_mul_le_mul_left hbound Real.two_pi_pos

/-- Interpolation at the simple zeros `a_j`, `j ∈ S`, of `B`. Let `B(z) = (z - a_j) g_j(z)` with
`g_j(a_j) ≠ 0`, all functions being holomorphic in the open set `V`, where `B` has no other zeros.
Then `f = h B + ∑_j f(a_j) / g_j(a_j) · g_j` in `V`, with `h` holomorphic. -/
private lemma exists_eq_mul_add_sum {κ : Type*} (S : Finset κ) {a : κ → ℂ} (hinj : Set.InjOn a S)
    {V : Set ℂ} (hV : IsOpen V) {f B : ℂ → ℂ} {g : κ → ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hB : DifferentiableOn ℂ B V) (hg : ∀ j ∈ S, DifferentiableOn ℂ (g j) V)
    (hBg : ∀ j ∈ S, ∀ z, B z = (z - a j) * g j z) (hgne : ∀ j ∈ S, g j (a j) ≠ 0)
    (hzero : ∀ z ∈ V, B z = 0 → ∃ j ∈ S, z = a j) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, f z = h z * B z + ∑ j ∈ S, f (a j) / g j (a j) * g j z := by
  have hsimple : ∀ z ∈ V, B z = 0 → deriv B z ≠ 0 := by
    intro z hz h
    obtain ⟨j, hj, rfl⟩ := hzero z hz h
    have hd := ((hasDerivAt_id (a j)).sub_const (a j)).fun_mul
      ((hg j hj).differentiableAt (hV.mem_nhds hz)).hasDerivAt
    rw [show B = fun z ↦ (z - a j) * g j z from funext (hBg j hj),
      show deriv (fun z ↦ (z - a j) * g j z) (a j) = g j (a j) from hd.deriv.trans (by simp)]
    exact hgne j hj
  have hF0 : ∀ z ∈ V, B z = 0 → f z - ∑ j ∈ S, f (a j) / g j (a j) * g j z = 0 := by
    intro z hz h
    obtain ⟨j, hj, rfl⟩ := hzero z hz h
    rw [Finset.sum_eq_single_of_mem j hj fun i hi hij ↦ ?_, div_mul_cancel₀ _ (hgne j hj),
      sub_self]
    rw [hBg i hi] at h
    rw [(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun e ↦ hij (hinj hi hj e.symm)), mul_zero]
  obtain ⟨h, hhd, hh⟩ := exists_eq_mul_of_simple_zeros hV
    (hf.sub (DifferentiableOn.fun_sum fun j hj ↦ (hg j hj).const_mul _)) hB hsimple hF0
  exact ⟨h, hhd, fun z hz ↦ sub_eq_iff_eq_add.1 (hh z hz)⟩

/-- The estimate of `CI.norm_sum_div_blaschke_le` for a function `f` holomorphic in a neighbourhood
`W` of the closed unit disc, with `|f| ≤ C` on the unit circle. -/
private lemma norm_sum_div_blaschke_le_aux {κ : Type*} [DecidableEq κ] (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {C : ℝ} {W : Set ℂ}
    (hW : IsOpen W) (hsub : Metric.closedBall 0 1 ⊆ W) (hf : DifferentiableOn ℂ f W)
    (hC : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
  set b : κ → ℂ → ℂ := fun l z ↦ (z - a l) / (1 - conj (a l) * z) with hb
  set B : ℂ → ℂ := fun z ↦ ∏ l ∈ S, b l z with hB
  set g : κ → ℂ → ℂ := fun j z ↦ (1 - conj (a j) * z)⁻¹ * ∏ l ∈ S.erase j, b l z with hg
  set r : κ → ℂ := fun j ↦ f (a j) / g j (a j) with hr
  have hBg : ∀ j ∈ S, ∀ z, B z = (z - a j) * g j z := by
    intro j hj z
    simp only [hB, hg]
    rw [← Finset.mul_prod_erase S _ hj, ← mul_assoc, ← div_eq_mul_inv]
  set V : Set ℂ := W ∩ ⋂ l ∈ S, {z | 1 - conj (a l) * z ≠ 0}
  have hVo : IsOpen V := hW.inter <| isOpen_biInter_finset fun l _ ↦
    isOpen_ne_fun (by fun_prop) continuous_const
  have hVsub : Metric.closedBall 0 1 ⊆ V := fun z hz ↦
    ⟨hsub hz, mem_iInter₂.2 fun l hl ↦
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.1 hz) (ha l hl)⟩
  have haV : ∀ j ∈ S, a j ∈ V := fun j hj ↦
    hVsub (mem_closedBall_zero_iff.2 (ha j hj).le)
  have hden : ∀ z ∈ V, ∀ l ∈ S, 1 - conj (a l) * z ≠ 0 := fun z hz l hl ↦
    mem_iInter₂.1 hz.2 l hl
  have hbd : ∀ l ∈ S, DifferentiableOn ℂ (b l) V := fun l hl ↦
    (differentiableOn_id.sub_const _).div
      ((differentiableOn_id.const_mul _).const_sub _) fun z hz ↦ hden z hz l hl
  have hgd : ∀ j ∈ S, DifferentiableOn ℂ (g j) V := fun j hj ↦
    (((differentiableOn_id.const_mul _).const_sub _).inv fun z hz ↦ hden z hz j hj).mul
      (DifferentiableOn.fun_finsetProd fun l hl ↦ hbd l (Finset.mem_of_mem_erase hl))
  have hgne : ∀ j ∈ S, g j (a j) ≠ 0 := by
    intro j hj
    refine mul_ne_zero (inv_ne_zero (hden _ (haV j hj) j hj))
      (Finset.prod_ne_zero_iff.2 fun l hl ↦ ?_)
    obtain ⟨hlj, hl⟩ := Finset.mem_erase.1 hl
    exact div_ne_zero (sub_ne_zero.2 fun h ↦ hlj (hinj hl hj h.symm))
      (hden _ (haV j hj) l hl)
  have hBd : DifferentiableOn ℂ B V := DifferentiableOn.fun_finsetProd hbd
  have hzero : ∀ z ∈ V, B z = 0 → ∃ j ∈ S, z = a j := by
    intro z hz h
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.1 h
    exact ⟨j, hj, sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right (hden z hz j hj))⟩
  obtain ⟨h, hhd, hfh⟩ := exists_eq_mul_add_sum S hinj hVo (hf.mono inter_subset_left) hBd hgd
    hBg hgne hzero
  have hnB : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖B z‖ = 1 := fun z hz ↦ by
    rw [hB, norm_prod]
    exact Finset.prod_eq_one fun l hl ↦
      norm_blaschke_circle (ha l hl) (mem_sphere_zero_iff_norm.1 hz)
  have hne : ∀ j ∈ S, ∀ z ∈ Metric.sphere (0 : ℂ) 1, z - a j ≠ 0 := fun j hj z hz h ↦
    (ha j hj).ne (sub_eq_zero.1 h ▸ mem_sphere_zero_iff_norm.1 hz)
  have hdec : EqOn (fun z ↦ f z / B z) (fun z ↦ h z + ∑ j ∈ S, r j * (z - a j)⁻¹)
      (Metric.sphere 0 1) := by
    intro z hz
    have hBz : B z ≠ 0 := norm_ne_zero_iff.1 (by rw [hnB z hz]; exact one_ne_zero)
    have h1 : f z = h z * B z + ∑ j ∈ S, r j * g j z :=
      hfh z (hVsub (Metric.sphere_subset_closedBall hz))
    have h2 : ∑ j ∈ S, r j * g j z = B z * ∑ j ∈ S, r j * (z - a j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hBg j hj z]
      field_simp [hne j hj z hz]
    rw [div_eq_iff hBz]
    rw [h2] at h1
    linear_combination h1
  have hsum := norm_sum_le_of_eqOn_sphere S ha (hhd.diffContOnCl_ball hVsub)
    (hhd.continuousOn.mono (Metric.sphere_subset_closedBall.trans hVsub)) hdec fun z hz ↦ by
      rw [norm_div, hnB z hz, div_one]; exact hC z hz
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)) hsum
  have e : (1 - conj (a j) * a j) = ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; push_cast; ring
  simp only [hr, hg, hb, e]
  rw [div_mul_eq_div_div, div_inv_eq_mul]

/-- The residue theorem for `f / B` in the unit disc, where
`B(z) = ∏_{l ∈ S} (z - a_l) / (1 - ā_l z)` and `|f| ≤ C`: the sum of the residues `f(a_j) / B'(a_j)`
has modulus at most `C`. Here `B'(a_j) = (1 - |a_j|²)⁻¹ ∏_{l ≠ j} (a_j - a_l) / (1 - ā_l a_j)`. -/
theorem norm_sum_div_blaschke_le {κ : Type*} [DecidableEq κ] (S : Finset κ) {a : κ → ℂ}
    (ha : ∀ j ∈ S, ‖a j‖ < 1) (hinj : Set.InjOn a S) {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hC : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    ‖∑ j ∈ S, f (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ‖∑ j ∈ S, f (t * a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) /
      ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j))‖ ≤ C := by
    intro t ht
    have hmaps : ∀ z : ℂ, ‖z‖ < 1 / t → (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, mul_comm]
      exact (lt_div_iff₀ ht.1).1 hz
    have h1t : 1 < 1 / t := (one_lt_div ht.1).2 ht.2
    refine norm_sum_div_blaschke_le_aux S ha hinj (f := fun z ↦ f (t * z))
      (W := Metric.ball 0 (1 / t)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball h1t) ?_ fun z hz ↦ ?_
    · exact hf.comp (differentiableOn_id.const_mul _) fun z hz ↦
        hmaps z (mem_ball_zero_iff.1 hz)
    · exact hC _ (hmaps z (by rwa [mem_sphere_zero_iff_norm.1 hz]))
  have hlim : ∀ j ∈ S, Tendsto (fun t : ℝ ↦ f (t * a j)) (𝓝[<] 1) (𝓝 (f (a j))) := by
    intro j hj
    have hfc : ContinuousAt f (a j) := (hf.differentiableAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (ha j hj)))).continuousAt
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ) * a j) (𝓝 1) (𝓝 (a j)) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ)).mul_const (a j)
    exact (hfc.tendsto.comp h1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (tendsto_finsetSum S fun j hj ↦
    ((hlim j hj).mul_const _).div_const _).norm ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  exact key t ht

/-- The pseudohyperbolic distance is invariant under `z ↦ (z - c) / (z - c̄)`. -/
private lemma norm_sub_div_one_sub_conj_mul {c z w : ℂ} (hc : 0 < c.im) (hz : 0 < z.im)
    (hw : 0 < w.im) :
    ‖((z - c) / (z - conj c) - (w - c) / (w - conj c)) /
      (1 - conj ((w - c) / (w - conj c)) * ((z - c) / (z - conj c)))‖ = pdist z w := by
  have h1 : z - conj c ≠ 0 := sub_conj_ne_zero hz hc
  have h2 : w - conj c ≠ 0 := sub_conj_ne_zero hw hc
  have h3 : conj w - c ≠ 0 := fun h ↦ h2 (by simpa using congrArg conj h)
  have : conj w - z ≠ 0 := fun h ↦ sub_conj_ne_zero hz hw (by linear_combination -h)
  have h5 : c - conj c ≠ 0 := sub_conj_ne_zero hc hc
  have e1 : (z - c) / (z - conj c) - (w - c) / (w - conj c) =
      (z - w) * (c - conj c) / ((z - conj c) * (w - conj c)) := by
    field_simp
    ring
  have e2 : 1 - conj ((w - c) / (w - conj c)) * ((z - c) / (z - conj c)) =
      (conj w - z) * (c - conj c) / ((conj w - c) * (z - conj c)) := by
    rw [map_div₀, map_sub, map_sub, conj_conj]
    field_simp
    ring
  have e3 : ‖conj w - c‖ = ‖w - conj c‖ := by
    rw [← RCLike.norm_conj, map_sub, conj_conj]
  have e4 : ‖conj w - z‖ = ‖z - conj w‖ := norm_sub_rev _ _
  have n1 := norm_ne_zero_iff.2 h1
  have n2 := norm_ne_zero_iff.2 h2
  have n4 : ‖z - conj w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_conj_ne_zero hz hw)
  have n5 := norm_ne_zero_iff.2 h5
  rw [e1, e2, pdist]
  simp only [norm_div, norm_mul, e3, e4]
  field_simp

/-- The inequality `c_H ≤ M` for finite sums and finite products:
`∑_{j ∈ S} 4 y_k y_j / |z_k - z̄_j|² / ∏_{l ∈ S, l ≠ j} |(z_j - z_l) / (z_j - z̄_l)| ≤ M(Z)`, for
each index `k` and each finite set `S`. -/
theorem sum_div_prod_pdist_le_interpConst [DecidableEq ι] (hZ : IsSequence Z)
    (hM : interpConst Z ≠ ∞) (k : ι) (S : Finset ι) :
    ∑ j ∈ S, 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 /
      ∏ l ∈ S.erase j, pdist (Z j) (Z l) ≤ (interpConst Z).toReal := by
  have hk := hZ.im_pos k
  set a : ι → ℂ := fun j ↦ (Z j - Z k) / (Z j - conj (Z k))
  have hψ : ∀ j, ofDisc (Z k) (a j) = Z j := fun j ↦ ofDisc_div hk (hZ.im_pos j)
  have ha1 : ∀ j, ‖a j‖ < 1 := fun j ↦ pdist_lt_one (hZ.im_pos j) hk
  have hinj : Set.InjOn a S := fun i _ j _ h ↦
    hZ.injective (by rw [← hψ i, ← hψ j, h])
  set P : ι → ℂ := fun j ↦ ∏ l ∈ S.erase j, ((a j - a l) / (1 - conj (a l) * a j)) with hP
  have hPn : ∀ j, ‖P j‖ = ∏ l ∈ S.erase j, pdist (Z j) (Z l) := fun j ↦ by
    rw [hP, norm_prod]
    exact Finset.prod_congr rfl fun l _ ↦
      norm_sub_div_one_sub_conj_mul hk (hZ.im_pos j) (hZ.im_pos l)
  have hPpos : ∀ j, 0 < ‖P j‖ := fun j ↦ by
    rw [hPn]
    refine Finset.prod_pos fun l hl ↦ pdist_pos (hZ.im_pos j) (hZ.im_pos l) fun h ↦ ?_
    exact (Finset.mem_erase.1 hl).1 (hZ.injective h).symm
  set w : ι → ℂ := fun j ↦ if j ∈ S then P j / (‖P j‖ : ℂ) else 0 with hw
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ by
    simp only [hw]
    split_ifs
    · rw [norm_div, norm_real, norm_norm, div_self (hPpos j).ne']
    · simp
  obtain ⟨f, hfd, hfb, hfi⟩ :=
    exists_interpolation_of_interpConst_ne_top hZ hM hw1 zero_le_one
  have h := norm_sum_div_blaschke_le S (a := a) (f := f ∘ ofDisc (Z k))
    (C := (interpConst Z).toReal) (fun j _ ↦ ha1 j) hinj
    (hfd.comp (differentiableOn_ofDisc _) fun z hz ↦ ofDisc_mem hk (mem_ball_zero_iff.1 hz))
    fun z hz ↦ (hfb _ (ofDisc_mem hk (mem_ball_zero_iff.1 hz))).trans_eq (mul_one _)
  set T : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 /
    ∏ l ∈ S.erase j, pdist (Z j) (Z l) with hT
  have e : ∑ j ∈ S, (f ∘ ofDisc (Z k)) (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) / P j =
      ((∑ j ∈ S, T j : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : 1 - ‖a j‖ ^ 2 = 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 := by
      change 1 - pdist (Z j) (Z k) ^ 2 = _
      rw [pdist_comm, one_sub_pdist_sq hk (hZ.im_pos j)]
    have h2 : P j ≠ 0 := norm_pos_iff.1 (hPpos j)
    have h3 : (‖P j‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (hPpos j).ne'
    rw [Function.comp_apply, hψ, hfi, h1]
    simp only [hw, ite_eq_left hj, hT, ← hPn]
    rw [ofReal_div _ ‖P j‖]
    field_simp
  change ‖∑ j ∈ S, (f ∘ ofDisc (Z k)) (a j) * ((1 - ‖a j‖ ^ 2 : ℝ) : ℂ) / P j‖ ≤ _ at h
  rw [e, norm_real] at h
  exact (le_abs_self _).trans h

/-- The first inequality of (3): `c_H(Z) ≤ M(Z)`. -/
theorem havinConst_le_interpConst (hZ : IsSequence Z) :
    havinConst Z ≤ interpConst Z := by
  classical
  rcases eq_or_ne (interpConst Z) ∞ with hM | hM
  · rw [hM]; exact le_top
  refine iSup_le fun k ↦ ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S₀ ↦ ?_
  set t : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ div_nonneg
    (mul_nonneg (mul_nonneg zero_le_four (hZ.im_pos k).le) (hZ.im_pos j).le) (sq_nonneg _)
  set P : Finset ι → ι → ℝ := fun S j ↦ ∏ l ∈ S.erase j, pdist (Z j) (Z l)
  have hlim : ∀ j, Tendsto (fun S ↦ P S j) atTop (𝓝 (blaschkeAt Z j (Z j))) := by
    intro j
    have hsub : Tendsto (fun S : Finset ι ↦ S.subtype (· ≠ j)) atTop atTop :=
      tendsto_atTop_finset_of_monotone
        (fun S T h x hx ↦ Finset.mem_subtype.2 (h (Finset.mem_subtype.1 hx)))
        fun x ↦ ⟨{x.val}, Finset.mem_subtype.2 (Finset.mem_singleton_self _)⟩
    refine ((hasProd_blaschkeAt hZ j (hZ.im_pos j)).comp hsub).congr fun S ↦ ?_
    rw [Function.comp_apply,
      Finset.prod_subtype_eq_prod_filter (f := fun l ↦ pdist (Z j) (Z l)), Finset.filter_ne']
  have htend : Tendsto (fun S ↦ ∑ j ∈ S₀, ENNReal.ofReal (t j) / ENNReal.ofReal (P S j)) atTop
      (𝓝 (∑ j ∈ S₀, ENNReal.ofReal (t j) / ENNReal.ofReal (blaschkeAt Z j (Z j)))) :=
    tendsto_finsetSum _ fun j _ ↦ ENNReal.Tendsto.const_div
      (ENNReal.tendsto_ofReal (hlim j)) (Or.inr ENNReal.ofReal_ne_top)
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have hPpos : ∀ j, 0 < P S j := fun j ↦ Finset.prod_pos fun l hl ↦
    pdist_pos (hZ.im_pos j) (hZ.im_pos l) fun h ↦
      (Finset.mem_erase.1 hl).1 (hZ.injective h).symm
  have h0 : ∀ j, 0 ≤ t j / P S j := fun j ↦ div_nonneg (ht0 j) (hPpos j).le
  rw [Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_div_of_pos (hPpos j)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ h0 j, ← ENNReal.ofReal_toReal hM]
  exact ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg hS
    fun j _ _ ↦ h0 j).trans (sum_div_prod_pdist_le_interpConst hZ hM k S))

/-- The term `j = k` of the sum in `c_H(Z)`: `4 y² / |z - z̄|² = 1` for `y = Im z`. -/
private lemma four_mul_im_div_self {z : ℂ} (hz : 0 < z.im) :
    4 * z.im * z.im / ‖z - conj z‖ ^ 2 = 1 := by
  rw [norm_sub_conj_self hz]
  field_simp
  ring

/-- The lower bound `1 / δ(Z) ≤ c_H(Z)`. -/
theorem inv_carlesonDelta_le_havinConst (hZ : IsSequence Z) :
    (carlesonDelta Z)⁻¹ ≤ havinConst Z := by
  rw [carlesonDelta, ENNReal.inv_iInf]
  refine iSup_le fun k ↦ le_iSup_of_le k (le_trans (le_of_eq ?_) (le_tsum _ k))
  rw [four_mul_im_div_self (hZ.im_pos k), ENNReal.ofReal_one, one_div]

/-- The upper bound `c_H(Z) ≤ (1 + 2 log (1 / δ(Z))) / δ(Z)`. -/
theorem havinConst_le_log (hZ : IsSequence Z) (hδ : 0 < carlesonDelta Z) :
    havinConst Z ≤ ENNReal.ofReal
      ((1 + 2 * Real.log (1 / (carlesonDelta Z).toReal)) / (carlesonDelta Z).toReal) := by
  classical
  refine iSup_le fun k ↦ ?_
  set δ := (carlesonDelta Z).toReal
  have hle : ∀ j, carlesonDelta Z ≤ ENNReal.ofReal (blaschkeAt Z j (Z j)) := fun j ↦
    iInf_le _ j
  have htop : carlesonDelta Z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle k)
  have hδ0 : 0 < δ := ENNReal.toReal_pos hδ.ne' htop
  have hδb : ∀ j, δ ≤ blaschkeAt Z j (Z j) := fun j ↦
    ENNReal.toReal_le_of_le_ofReal (blaschkeAt_nonneg _ _ _) (hle j)
  have hk := hZ.im_pos k
  set t : ι → ℝ := fun j ↦ 4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2 with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ div_nonneg
    (mul_nonneg (mul_nonneg zero_le_four hk.le) (hZ.im_pos j).le) (sq_nonneg _)
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S ↦ ?_
  have hterm : ∀ j ∈ S, ENNReal.ofReal (t j) / ENNReal.ofReal (blaschkeAt Z j (Z j)) ≤
      ENNReal.ofReal (t j / δ) := fun j _ ↦ by
    rw [ENNReal.ofReal_div_of_pos hδ0]
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (hδb j)) _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (ht0 j) hδ0.le, ← Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hδ0.le)
  have hpos : ∀ j ∈ S.erase k, 0 < pdist (Z k) (Z j) := fun j hj ↦
    pdist_pos hk (hZ.im_pos j) fun h ↦ (Finset.mem_erase.1 hj).1 (hZ.injective h).symm
  have hlog : ∀ j ∈ S.erase k, t j ≤ -2 * Real.log (pdist (Z k) (Z j)) := fun j hj ↦ by
    have h := Real.log_le_sub_one_of_pos (pow_pos (hpos j hj) 2)
    rw [Real.log_pow, one_sub_pdist_sq hk (hZ.im_pos j) |> fun e ↦
      show pdist (Z k) (Z j) ^ 2 - 1 = -t j by simp only [ht]; linarith] at h
    push_cast at h
    linarith
  have hprod : δ ≤ ∏ j ∈ S.erase k, pdist (Z k) (Z j) := by
    refine (hδb k).trans ((blaschkeAt_le_prod hZ k hk (S.subtype (· ≠ k))).trans_eq ?_)
    rw [Finset.prod_subtype_eq_prod_filter (f := fun l ↦ pdist (Z k) (Z l)), Finset.filter_ne']
  have hsum : ∑ j ∈ S.erase k, t j ≤ 2 * Real.log (1 / δ) := by
    refine (Finset.sum_le_sum hlog).trans ?_
    rw [← Finset.mul_sum, ← Real.log_prod fun j hj ↦ (hpos j hj).ne', one_div, Real.log_inv]
    have := Real.log_le_log hδ0 hprod
    linarith
  have htk : t k = 1 := four_mul_im_div_self hk
  calc ∑ j ∈ S, t j ≤ ∑ j ∈ insert k (S.erase k), t j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_erase_subset _ _)
          fun j _ _ ↦ ht0 j
    _ = 1 + ∑ j ∈ S.erase k, t j := by
        rw [Finset.sum_insert (Finset.notMem_erase _ _), htk]
    _ ≤ 1 + 2 * Real.log (1 / δ) := by linarith

/-- The explicit bound `M(Z) ≤ (2e + 4e log (1 / δ(Z))) / δ(Z)`. -/
theorem interpConst_le_log [Countable ι] (hZ : IsSequence Z)
    (hδ : 0 < carlesonDelta Z) :
    interpConst Z ≤ ENNReal.ofReal
      ((2 * Real.exp 1 + 4 * Real.exp 1 * Real.log (1 / (carlesonDelta Z).toReal)) /
        (carlesonDelta Z).toReal) := by
  refine (interpConst_le_exp_mul_havinJonesConst hZ).trans ?_
  refine (mul_le_mul_right ((havinJonesConst_le_two_mul_havinConst hZ).trans
    (mul_le_mul_right (havinConst_le_log hZ hδ) 2)) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  ring

/-- **Carleson's interpolation theorem**: `Z` is an interpolating sequence if and only if
`δ(Z) > 0`. -/
theorem isInterpolating_iff_carlesonDelta_pos [Countable ι] (hZ : IsSequence Z) :
    IsInterpolating Z ↔ 0 < carlesonDelta Z := by
  rw [← interpConst_lt_top_iff hZ]
  refine ⟨fun hM ↦ ?_, fun hδ ↦ (interpConst_le_log hZ hδ).trans_lt ENNReal.ofReal_lt_top⟩
  have h := ((inv_carlesonDelta_le_havinConst hZ).trans
    (havinConst_le_interpConst hZ)).trans_lt hM
  exact pos_iff_ne_zero.2 (ENNReal.inv_ne_top.1 h.ne)

/-- If `Z` consists of one point, then `c_H(Z) = M(Z) = c_J(Z) = 1` and `c_HJ(Z) = 2`. So the first
and the last inequality of (3) are equalities. -/
theorem characteristics_of_unique (hZ : IsSequence Z) [Unique ι] :
    havinConst Z = 1 ∧ interpConst Z = 1 ∧ jonesConst Z = 1 ∧ havinJonesConst Z = 2 := by
  obtain ⟨k⟩ : Nonempty ι := ⟨default⟩
  have hsup : ∀ F : ι → ℝ≥0∞, ⨆ i, F i = F k := fun F ↦ by
    rw [iSup_unique, Unique.eq_default k]
  have hy := hZ.im_pos k
  have hb : ∀ j, blaschkeAt Z j (Z j) = 1 := fun j ↦ by
    have : IsEmpty {i // i ≠ j} := ⟨fun i ↦ i.property (Subsingleton.elim _ _)⟩
    exact tprod_empty
  have hH : havinConst Z = 1 := by
    rw [havinConst, hsup, tsum_eq_single k fun j hj ↦ (hj (Subsingleton.elim _ _)).elim,
      hb, four_mul_im_div_self hy, ENNReal.ofReal_one, div_one]
  have hM : interpConst Z = 1 := by
    refine le_antisymm (interpConst_le fun w hw ↦ ?_) (hH ▸ havinConst_le_interpConst hZ)
    refine ⟨fun _ ↦ w k, differentiableOn_const _, fun _ _ ↦ ?_, fun j ↦ ?_⟩
    · rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hw k)
    · rw [Subsingleton.elim j k]
  have hterm : ∀ u : ℂ → ℝ, jonesConstOf Z u = ENNReal.ofReal (u I) := fun u ↦ by
    rw [jonesConstOf, hsup, tsum_eq_single (⟨k, le_rfl⟩ : {j // (Z j).im ≤ (Z k).im})
      fun j hj ↦ (hj (Subtype.ext (Subsingleton.elim _ _))).elim]
    change ENNReal.ofReal (u (toI (Z k) (Z k))) / ENNReal.ofReal (blaschkeAt Z k (Z k)) = _
    rw [toI_self hy, hb, ENNReal.ofReal_one, div_one]
  have hJ : jonesConst Z = 1 := by
    have h1 : IsAdmissible (fun _ ↦ 1) (fun _ ↦ 1) :=
      ⟨differentiableOn_const _, rfl, fun z _ ↦ harmonicAt_const _, fun _ _ ↦ by simp,
        fun v _ hv z hz ↦ by simpa using hv z hz⟩
    refine le_antisymm ?_ (le_iInf fun g ↦ le_iInf fun u ↦ le_iInf fun hg ↦ ?_)
    · refine iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le h1 ?_))
      rw [hterm, ENNReal.ofReal_one]
    · rw [hterm, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal hg.one_le_apply_I
  refine ⟨hH, hM, hJ, ?_⟩
  have h2 : 4 * (Z k).im * ((Z k).im + (Z k).im) / ‖Z k - conj (Z k)‖ ^ 2 = 2 := by
    rw [norm_sub_conj_self hy]
    field_simp
    ring
  rw [havinJonesConst, hsup, tsum_eq_single (⟨k, le_rfl⟩ : {j // (Z j).im ≤ (Z k).im})
    fun j hj ↦ (hj (Subtype.ext (Subsingleton.elim _ _))).elim]
  change ENNReal.ofReal (4 * (Z k).im * ((Z k).im + (Z k).im) / ‖Z k - conj (Z k)‖ ^ 2) /
    ENNReal.ofReal (blaschkeAt Z k (Z k)) = 2
  rw [h2, hb, ENNReal.ofReal_one, div_one, ENNReal.ofReal_ofNat]

end CI

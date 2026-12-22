/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Convex.SimplyConnected
public import TauCeti.Analysis.Complex.Harmonic.Conjugate
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.PositiveHarmonic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
public import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Function theory in the upper half-plane

Elementary facts on the points of the upper half-plane and on the pseudohyperbolic distance, normal
families, division by functions with simple zeros, the Schwarz lemma for a finite set of zeros,
Harnack's inequality, harmonic functions as real parts, and holomorphic logarithms.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

/-- `z - w̄ ≠ 0` for `z` and `w` in the upper half-plane. -/
theorem sub_conj_ne_zero {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : z - conj w ≠ 0 :=
  UpperHalfPlane.coe_sub_conj_ne_zero ⟨w, hw⟩ ⟨z, hz⟩

/-- `|z - w̄| = |w - z̄|`. -/
theorem norm_sub_conj_comm (z w : ℂ) : ‖z - conj w‖ = ‖w - conj z‖ := by
  rw [← RCLike.norm_conj, map_sub, conj_conj, norm_sub_rev]

/-- `|z - z̄| = 2 Im z` for `z` in the upper half-plane. -/
theorem norm_sub_conj_self {z : ℂ} (hz : 0 < z.im) : ‖z - conj z‖ = 2 * z.im := by
  rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]

/-- The point `i` lies in the upper half-plane. -/
theorem I_mem_upperHalfPlaneSet : I ∈ upperHalfPlaneSet :=
  UpperHalfPlane.I.im_pos

/-- The points `iy`, `y > 0`, lie in the upper half-plane. -/
theorem ofReal_mul_I_mem_upperHalfPlaneSet {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * I ∈ upperHalfPlaneSet := by
  simpa using TauCeti.add_mul_I_mem_upperHalfPlaneSet 0 hy

/-- The upper half-plane is preconnected. -/
theorem isPreconnected_upperHalfPlaneSet : IsPreconnected upperHalfPlaneSet :=
  (convex_halfSpace_im_gt 0).isPreconnected

/-- The upper half-plane is simply connected. -/
theorem isSimplyConnected_upperHalfPlaneSet : IsSimplyConnected upperHalfPlaneSet :=
  (convex_halfSpace_im_gt 0).isSimplyConnected ⟨I, I_mem_upperHalfPlaneSet⟩

/-- Montel's theorem for uniformly bounded sequences in the upper half-plane. -/
theorem exists_subseq_tendstoLocallyUniformlyOn {f : ℕ → ℂ → ℂ} {C : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hC : ∀ n, ∀ z ∈ upperHalfPlaneSet, ‖f n z‖ ≤ C) :
    ∃ (F : ℂ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ DifferentiableOn ℂ F upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖F z‖ ≤ C) ∧
      TendstoLocallyUniformlyOn (fun n ↦ f (φ n)) F atTop upperHalfPlaneSet := by
  obtain ⟨φ, g, h1, h2, h3⟩ := TauCeti.montel isOpen_upperHalfPlaneSet hf
    (TauCeti.isLocallyBoundedOn_def.2 fun K hK _ ↦ ⟨C, fun n z hz ↦ hC n z (hK hz)⟩)
  exact ⟨g, φ, h1, h2, fun z hz ↦ le_of_tendsto (h3.tendsto_at hz).norm
    (.of_forall fun n ↦ hC _ z hz), h3⟩

/-- A bounded pointwise limit of holomorphic functions is holomorphic. -/
theorem differentiableOn_of_tendsto_of_norm_le {f : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) upperHalfPlaneSet)
    (hC : ∀ n, ∀ z ∈ upperHalfPlaneSet, ‖f n z‖ ≤ C)
    (hlim : ∀ z ∈ upperHalfPlaneSet, Tendsto (fun n ↦ f n z) atTop (𝓝 (F z))) :
    DifferentiableOn ℂ F upperHalfPlaneSet := by
  obtain ⟨G, φ, hφ, hG, -, h⟩ := exists_subseq_tendstoLocallyUniformlyOn hf hC
  exact hG.congr fun z hz ↦
    tendsto_nhds_unique ((hlim z hz).comp hφ.tendsto_atTop) (h.tendsto_at hz)

/-- Division by a holomorphic function with simple zeros: if `f` and `s` are holomorphic in the open
set `V`, all zeros of `s` in `V` are simple and `f` vanishes at each of them, then `f = h s` in `V`
with `h` holomorphic. -/
theorem exists_eq_mul_of_simple_zeros {V : Set ℂ} (hV : IsOpen V) {f s : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hs : DifferentiableOn ℂ s V)
    (hsimple : ∀ z ∈ V, s z = 0 → deriv s z ≠ 0) (hzero : ∀ z ∈ V, s z = 0 → f z = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h V ∧ ∀ z ∈ V, f z = h z * s z := by
  let h : ℂ → ℂ := fun z ↦ if s z = 0 then deriv f z / deriv s z else f z / s z
  refine ⟨h, fun z₀ hz₀ ↦ DifferentiableAt.differentiableWithinAt ?_, fun z hz ↦ ?_⟩
  · have hVz := hV.mem_nhds hz₀
    have hfa := hf.differentiableAt hVz
    have hsa := hs.differentiableAt hVz
    by_cases h0 : s z₀ = 0
    · have hdf := ((Complex.differentiableOn_dslope hVz).2 hf).differentiableAt hVz
      have hds := ((Complex.differentiableOn_dslope hVz).2 hs).differentiableAt hVz
      have hne : dslope s z₀ z₀ ≠ 0 := by
        rw [dslope_same]
        exact hsimple z₀ hz₀ h0
      refine (hdf.fun_div hds hne).congr_of_eventuallyEq ?_
      filter_upwards [hds.continuousAt.eventually_ne hne] with z hz
      by_cases hzz : z = z₀
      · subst hzz
        simp [h, h0]
      have e1 := sub_smul_dslope s z₀ z
      have e2 := sub_smul_dslope f z₀ z
      rw [h0, sub_zero, smul_eq_mul] at e1
      rw [hzero z₀ hz₀ h0, sub_zero, smul_eq_mul] at e2
      have hsz : s z ≠ 0 := e1 ▸ mul_ne_zero (sub_ne_zero.2 hzz) hz
      simp only [h, hsz, ite_false]
      rw [← e1, ← e2, mul_div_mul_left _ _ (sub_ne_zero.2 hzz)]
    · refine (hfa.fun_div hsa h0).congr_of_eventuallyEq ?_
      filter_upwards [hsa.continuousAt.eventually_ne h0] with z hz
      simp [h, hz]
  · by_cases h0 : s z = 0
    · simp [h0, hzero z hz h0]
    · simp [h, h0]

/-- The conformal map `w ↦ (a - ā w) / (1 - w)` from the unit disc onto the upper half-plane that
sends `0` to `a`. -/
def ofDisc (a w : ℂ) : ℂ := (a - conj a * w) / (1 - w)

/-- For `a` in the upper half-plane, `CI.ofDisc a` maps the unit disc into the upper half-plane. -/
theorem ofDisc_mem {a w : ℂ} (ha : 0 < a.im) (hw : ‖w‖ < 1) : ofDisc a w ∈ upperHalfPlaneSet := by
  have h := ((UpperHalfPlane.discCoordinateHomeomorph ⟨a, ha⟩).symm (.mk w hw)).im_pos
  rwa [← UpperHalfPlane.coe_im, UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply] at h

/-- `CI.ofDisc a` is holomorphic in the unit disc. -/
theorem differentiableOn_ofDisc (a : ℂ) :
    DifferentiableOn ℂ (ofDisc a) (Metric.ball 0 1) := by
  refine fun w hw ↦ DifferentiableAt.differentiableWithinAt ?_
  have h1 : 1 - w ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    simp at hw
  unfold ofDisc
  fun_prop (disch := exact h1)

/-- `(z - a) / (z - ā)` is the inverse of `CI.ofDisc a`. -/
theorem ofDisc_div {a z : ℂ} (ha : 0 < a.im) (hz : 0 < z.im) :
    ofDisc a ((z - a) / (z - conj a)) = z := by
  have h := congrArg UpperHalfPlane.coe
    ((UpperHalfPlane.discCoordinateHomeomorph ⟨a, ha⟩).symm_apply_apply ⟨z, hz⟩)
  rwa [UpperHalfPlane.coe_discCoordinateHomeomorph_symm_apply,
    UpperHalfPlane.coe_discCoordinateHomeomorph_apply, UpperHalfPlane.discCoordinate_def] at h

/-- The pseudohyperbolic distance is nonnegative. -/
theorem pdist_nonneg (z w : ℂ) : 0 ≤ pdist z w :=
  norm_nonneg _

/-- The pseudohyperbolic distance is symmetric. -/
theorem pdist_comm (z w : ℂ) : pdist z w = pdist w z := by
  rw [pdist, pdist, norm_div, norm_div, norm_sub_rev, norm_sub_conj_comm]

/-- The pseudohyperbolic distance of two points of the upper half-plane is less than `1`. -/
theorem pdist_lt_one {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : pdist z w < 1 := by
  simpa only [pdist, UpperHalfPlane.discCoordinate_def] using
    UpperHalfPlane.norm_discCoordinate_lt_one ⟨w, hw⟩ ⟨z, hz⟩

/-- The pseudohyperbolic distance of two distinct points of the upper half-plane is positive. -/
theorem pdist_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) (h : z ≠ w) : 0 < pdist z w :=
  norm_pos_iff.2 (div_ne_zero (sub_ne_zero.2 h) (sub_conj_ne_zero hz hw))

/-- The identity `1 - |(z - w) / (z - w̄)|² = 4 Im z Im w / |z - w̄|²`. -/
theorem one_sub_pdist_sq {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    1 - pdist z w ^ 2 = 4 * z.im * w.im / ‖z - conj w‖ ^ 2 := by
  have h : normSq (z - conj w) ≠ 0 := (normSq_pos.2 (sub_conj_ne_zero hz hw)).ne'
  rw [pdist, norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, eq_div_iff h, sub_mul,
    div_mul_cancel₀ _ h, one_mul]
  simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
  ring

/-- The Schwarz lemma for one zero: a holomorphic function with `|f| ≤ C` in the upper half-plane
and `f(a) = 0` is `f(z) = h(z) (z - a) / (z - ā)`, with `h` holomorphic and `|h| ≤ C`. -/
theorem exists_eq_mul_sub_div_sub_conj {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) {a : ℂ}
    (ha : 0 < a.im) (hfa : f a = 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖h z‖ ≤ C) ∧
      ∀ z ∈ upperHalfPlaneSet, f z = h z * ((z - a) / (z - conj a)) := by
  let s : ℂ → ℂ := fun z ↦ (z - a) / (z - conj a)
  have hs : MapsTo s upperHalfPlaneSet (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    exact pdist_lt_one hz ha
  have hsd : DifferentiableOn ℂ s upperHalfPlaneSet := fun z hz ↦
    ((differentiableAt_id.sub_const a).fun_div (differentiableAt_id.sub_const (conj a))
      (sub_conj_ne_zero hz ha)).differentiableWithinAt
  have hmaps : MapsTo (ofDisc a) (Metric.ball 0 1) upperHalfPlaneSet := fun w hw ↦
    ofDisc_mem ha (mem_ball_zero_iff.1 hw)
  set F := f ∘ ofDisc a
  have hF : DifferentiableOn ℂ F (Metric.ball 0 1) := hf.comp (differentiableOn_ofDisc a) hmaps
  have hF0 : F 0 = 0 := by simp [F, ofDisc, hfa]
  have hFs : ∀ z ∈ upperHalfPlaneSet, F (s z) = f z := fun z hz ↦
    congrArg f (ofDisc_div ha hz)
  refine ⟨fun z ↦ dslope F 0 (s z), ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 one_pos)).2 hF).comp hsd hs
  · simpa using Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := C) hF
      (fun w hw ↦ by rw [hF0, mem_closedBall_zero_iff]; exact hC _ (hmaps hw)) (hs hz)
  · have := sub_smul_dslope F 0 (s z)
    rw [hF0, sub_zero, sub_zero, smul_eq_mul, hFs z hz] at this
    rw [← this, mul_comm]

/-- The Schwarz lemma for finitely many zeros: a holomorphic function with `|f| ≤ C` in the upper
half-plane that vanishes at `z_k`, `k ∈ S`, satisfies
`|f(z)| ≤ C ∏_{k ∈ S} |(z - z_k) / (z - z̄_k)|`. -/
theorem norm_le_mul_prod_pdist {κ : Type*} {f : ℂ → ℂ} {C : ℝ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) (hC : ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C)
    {Z : κ → ℂ} (hZ : IsSequence Z) (S : Finset κ) (h0 : ∀ k ∈ S, f (Z k) = 0)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ‖f z‖ ≤ C * ∏ k ∈ S, pdist z (Z k) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simpa using hC z hz
  | insert a S ha ih =>
    obtain ⟨h, hh, hhC, hfh⟩ := exists_eq_mul_sub_div_sub_conj hf hC (hZ.im_pos a)
      (h0 a (Finset.mem_insert_self a S))
    have hh0 : ∀ k ∈ S, h (Z k) = 0 := by
      intro k hk
      have e := hfh (Z k) (hZ.im_pos k)
      rw [h0 k (Finset.mem_insert_of_mem hk)] at e
      refine (mul_eq_zero.1 e.symm).resolve_right (div_ne_zero (sub_ne_zero.2 ?_)
        (sub_conj_ne_zero (hZ.im_pos k) (hZ.im_pos a)))
      exact fun hka ↦ ha (hZ.injective hka ▸ hk)
    rw [Finset.prod_insert ha, hfh z hz, norm_mul, mul_comm (pdist _ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih hh hhC hh0) (norm_nonneg _)

/-- Harnack's inequality: for two points `z`, `w` of the upper half-plane there is a constant `C`
with `u(z) ≤ C u(w)` for all nonnegative harmonic functions `u`. -/
theorem exists_harnack {z w : ℂ} (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ → ℝ, HarmonicOnNhd u upperHalfPlaneSet →
      (∀ ζ ∈ upperHalfPlaneSet, 0 ≤ u ζ) → u z ≤ C * u w := by
  obtain ⟨C, hC, h⟩ := ((isCompact_singleton (x := z)).insert w).harnack_inequality
    isOpen_upperHalfPlaneSet isPreconnected_upperHalfPlaneSet
    (by rintro ζ (rfl | rfl) <;> assumption)
  refine ⟨C + 1, by linarith, fun u hu h0 ↦ (h u hu h0 z (by simp) w (by simp)).trans ?_⟩
  gcongr
  · exact h0 w hw
  · linarith

/-- Harnack's inequality on the imaginary axis: `y u(iy)` is nondecreasing. -/
theorem mul_apply_mul_I_le {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, 0 ≤ u z) {y y' : ℝ} (hy : 0 < y) (hyy' : y ≤ y') :
    y * u (y * I) ≤ y' * u (y' * I) := by
  obtain ⟨c, ν, hc, -, h⟩ :=
    TauCeti.exists_eq_mul_im_add_upperHalfPlanePoissonIntegral hu h0
  have hy' : 0 < y' := hy.trans_le hyy'
  have hmono := TauCeti.monotoneOn_pi_mul_mul_upperHalfPlanePoissonIntegral_mul_I ν
    (mem_Ioi.2 hy) (mem_Ioi.2 hy') hyy'
  simp only [mul_assoc] at hmono
  have hP := le_of_mul_le_mul_left hmono Real.pi_pos
  rw [h _ (ofReal_mul_I_mem_upperHalfPlaneSet hy), h _ (ofReal_mul_I_mem_upperHalfPlaneSet hy')]
  simp only [mul_I_im, ofReal_re, mul_add]
  gcongr

/-- A harmonic function in the half-plane is the real part of a holomorphic function. -/
theorem exists_re_eq {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, (G z).re = u z := by
  obtain ⟨G, h1, h2⟩ := hu.exists_analyticOnNhd_re_eq_of_isSimplyConnected
    isOpen_upperHalfPlaneSet isSimplyConnected_upperHalfPlaneSet
  exact ⟨G, h1.differentiableOn, fun z hz ↦ h2 hz⟩

/-- A zero-free holomorphic function in the half-plane has a holomorphic logarithm. -/
theorem exists_exp_eq {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E upperHalfPlaneSet)
    (h0 : ∀ z ∈ upperHalfPlaneSet, E z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L upperHalfPlaneSet ∧
      ∀ z ∈ upperHalfPlaneSet, cexp (L z) = E z :=
  TauCeti.exists_differentiableOn_eqOn_exp_comp isSimplyConnected_upperHalfPlaneSet
    isOpen_upperHalfPlaneSet hE (by rintro ⟨z, hz, h⟩; exact h0 z hz h)

end CI

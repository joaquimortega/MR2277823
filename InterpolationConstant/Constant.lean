/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Blaschke
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded

/-!
# The constant of interpolation

The infimum that defines `M(Z)` is attained, and `M(Z) < ∞` if and only if `Z` is an interpolating
sequence.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

/-- `M(Z) ≤ C` if every problem `f (z_j) = w_j` with `|w_j| ≤ 1` has a holomorphic solution with
`|f| ≤ C` in the upper half-plane. -/
theorem interpConst_le {C : ℝ≥0∞} (h : ∀ w : ι → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ₑ ≤ C) ∧ ∀ j, f (Z j) = w j) : interpConst Z ≤ C :=
  sInf_le h

/-- The case `K = 1` of `CI.exists_interpolation_of_interpConst_ne_top`, by normal families. -/
private theorem exists_interpolation_of_norm_le_one (hZ : IsSequence Z)
    (hM : interpConst Z ≠ ∞) {w : ι → ℂ} (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (interpConst Z).toReal) ∧ ∀ j, f (Z j) = w j := by
  have : ∀ n : ℕ, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (interpConst Z).toReal + 1 / (n + 1)) ∧
      ∀ j, f (Z j) = w j := by
    intro n
    have hlt : interpConst Z < interpConst Z + ENNReal.ofReal (1 / (n + 1)) :=
      ENNReal.lt_add_right hM
        (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1 / (n + 1))).ne'
    obtain ⟨C, hC, hCl⟩ := sInf_lt_iff.1 hlt
    obtain ⟨f, h1, h2, h3⟩ := hC w hw
    refine ⟨f, h1, fun z hz ↦ ?_, h3⟩
    have := ENNReal.toReal_mono (by finiteness) ((h2 z hz).trans hCl.le)
    rwa [toReal_eNorm, ENNReal.toReal_add hM (by finiteness),
      ENNReal.toReal_ofReal (by positivity)] at this
  choose f h1 h2 h3 using this
  obtain ⟨F, φ, hφ, hF, -, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn
    (C := (interpConst Z).toReal + 1) h1 fun n z hz ↦ (h2 n z hz).trans (by
      gcongr
      exact div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity))
  refine ⟨F, hF, fun z hz ↦ ?_, fun j ↦ ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa using le_of_tendsto_of_tendsto' (hlim.tendsto_at hz).norm (this.const_add _)
      fun n ↦ h2 _ z hz
  · refine tendsto_nhds_unique (hlim.tendsto_at (hZ.im_pos j)) ?_
    simp [h3]

/-- An interpolating sequence has a finite constant of interpolation (open mapping theorem applied
to the restriction map on bounded holomorphic functions). -/
private theorem interpConst_lt_top_of_isInterpolating (hZ : ∀ j, 0 < (Z j).im)
    (h : IsInterpolating Z) : interpConst Z < ∞ := by
  let U : TopologicalSpace.Opens ℂ := ⟨upperHalfPlaneSet, isOpen_upperHalfPlaneSet⟩
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let z : C(ι, U) := ⟨fun j ↦ ⟨Z j, hZ j⟩, continuous_of_discreteTopology⟩
  let T : TauCeti.boundedHolomorphicFunctions ℂ U →L[ℂ] BoundedContinuousFunction ι ℂ :=
    (LinearMap.mkContinuous
      { toFun := fun f ↦ (f : BoundedContinuousFunction U ℂ).compContinuous z
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 (fun f ↦ by
          rw [one_mul]
          exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun j ↦
            BoundedContinuousFunction.norm_coe_le_norm (f : BoundedContinuousFunction U ℂ) _))
  have hs : Function.Surjective T := by
    intro w
    obtain ⟨f, hf, ⟨C, hC⟩, hw⟩ := h w ⟨‖w‖, w.norm_coe_le_norm⟩
    exact ⟨TauCeti.BoundedHolomorphicFunctions.of U f hf C hC,
      BoundedContinuousFunction.ext fun j ↦
        (TauCeti.BoundedHolomorphicFunctions.of_apply f hf C hC (z j)).trans (hw j)⟩
  obtain ⟨C, hC, hp⟩ := T.exists_preimage_norm_le hs
  refine lt_of_le_of_lt (interpConst_le (C := ENNReal.ofReal C) fun w hw ↦ ?_)
    ENNReal.ofReal_lt_top
  let w' : BoundedContinuousFunction ι ℂ :=
    .ofNormedAddCommGroup w continuous_of_discreteTopology 1 hw
  obtain ⟨F, hF, hn⟩ := hp w'
  have hw' : ‖w'‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 hw
  refine ⟨TauCeti.BoundedHolomorphicFunctions.extend F,
    TauCeti.BoundedHolomorphicFunctions.differentiableOn_extend F, fun ζ _ ↦ ?_, fun j ↦ ?_⟩
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      ((TauCeti.BoundedHolomorphicFunctions.norm_extend_apply_le F ζ).trans
        (hn.trans (mul_le_of_le_one_right hC.le hw')))
  · have := congrArg (fun q : BoundedContinuousFunction ι ℂ ↦ q j) hF
    exact (TauCeti.BoundedHolomorphicFunctions.extend_apply F (z j)).trans this

/-- The constant of interpolation is attained: if `M(Z) < ∞`, every problem `f (z_j) = w_j` with
`|w_j| ≤ K` has a holomorphic solution with `|f| ≤ M(Z) K`. -/
theorem exists_interpolation_of_interpConst_ne_top (hZ : IsSequence Z)
    (hM : interpConst Z ≠ ∞) {w : ι → ℂ} {K : ℝ} (hw : ∀ j, ‖w j‖ ≤ K) (hK : 0 ≤ K) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ (interpConst Z).toReal * K) ∧ ∀ j, f (Z j) = w j := by
  rcases hK.eq_or_lt with rfl | hK'
  · exact ⟨0, differentiableOn_const 0, by simp, fun j ↦ (norm_le_zero_iff.1 (hw j)).symm⟩
  have hKc : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK'.ne'
  have hnK : ‖(K : ℂ)‖ = K := by rw [norm_real, Real.norm_of_nonneg hK]
  have hv : ∀ j, ‖w j / K‖ ≤ 1 := fun j ↦ by
    rw [norm_div, hnK]
    exact div_le_one_of_le₀ (hw j) hK
  obtain ⟨f, hf, hfC, hfZ⟩ := exists_interpolation_of_norm_le_one hZ hM hv
  refine ⟨fun z ↦ K * f z, hf.const_mul _, fun z hz ↦ ?_, fun j ↦ ?_⟩
  · rw [norm_mul, hnK, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfC z hz) hK
  · simp only [hfZ, mul_div_cancel₀ _ hKc]

/-- `M(Z) < ∞` if and only if `Z` is an interpolating sequence (open mapping theorem). -/
theorem interpConst_lt_top_iff (hZ : IsSequence Z) :
    interpConst Z < ∞ ↔ IsInterpolating Z := by
  refine ⟨fun h w ⟨K, hK⟩ ↦ ?_, interpConst_lt_top_of_isInterpolating hZ.im_pos⟩
  obtain ⟨f, hf, hfC, hfZ⟩ := exists_interpolation_of_interpConst_ne_top hZ h.ne
    (fun j ↦ (hK j).trans (le_max_left K 0)) (le_max_right K 0)
  exact ⟨f, hf, ⟨_, hfC⟩, hfZ⟩

end CI

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
public import TauCeti.Analysis.Fourier.PaleyWiener.Converse

/-!
# The Paley–Wiener space (M01)

Representation of `PW_τ` by densities in `L²(-πτ, πτ)`, the Parseval identity on lattices, a
Phragmén–Lindelöf bound, the inequality `∑ |f(a)|² ≤ C ∫ |f|²` for separated sequences, and the
elementary facts on uniqueness sets of Section 2.1 of the paper.

## Implementation notes

* `exists_local_majorant` uses the average of `|f|²` on discs, so that no derivative of
  `f` is needed.
* `isUniquenessPW_union_iff` moves the zeros one at a time, by induction on the finite set, after
  removing the common points of the old and the new ones.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace DHM

variable {τ d : ℝ} {f g : ℂ → ℂ} {Λ : Set ℝ}

/-! ## Densities -/

/-- The Hilbert space `L²(-πτ, πτ)` of the densities of the functions of `PW_τ`. -/
abbrev PWDensity (τ : ℝ) : Type :=
  Lp ℂ 2 (volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ)))

/-- The function `z ↦ ∫_{-πτ}^{πτ} φ(s) e^{isz} ds` of `PW_τ` with density `φ`. -/
def pwFun (τ : ℝ) (φ : PWDensity τ) : ℂ → ℂ :=
  TauCeti.paleyWienerFunction (Real.pi * τ) φ

/-- A density is interval integrable. -/
private lemma intervalIntegrable_density (hτ : 0 ≤ τ) (φ : PWDensity τ) :
    IntervalIntegrable φ volume (-(Real.pi * τ)) (Real.pi * τ) := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_le_self ht)]
  exact (Lp.memLp φ).integrable one_le_two

theorem pwFun_add (hτ : 0 ≤ τ) (φ ψ : PWDensity τ) : pwFun τ (φ + ψ) = pwFun τ φ + pwFun τ ψ := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  unfold pwFun
  rw [TauCeti.paleyWienerFunction_congr_ae_restrict ht (Lp.coeFn_add φ ψ)]
  exact TauCeti.paleyWienerFunction_add (intervalIntegrable_density hτ φ)
    (intervalIntegrable_density hτ ψ)

theorem pwFun_smul (hτ : 0 ≤ τ) (c : ℂ) (φ : PWDensity τ) : pwFun τ (c • φ) = c • pwFun τ φ := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  unfold pwFun
  rw [TauCeti.paleyWienerFunction_congr_ae_restrict ht (Lp.coeFn_smul c φ)]
  exact TauCeti.paleyWienerFunction_smul c _ _

/-- The functions with a density in `L²(-πτ, πτ)` belong to `PW_τ`. -/
theorem memPW_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) : MemPW τ (pwFun τ φ) := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  exact ⟨TauCeti.differentiable_paleyWienerFunction _ _,
    ⟨_, TauCeti.norm_paleyWienerFunction_le_sqrt ht (Lp.memLp φ)⟩,
    TauCeti.memLp_paleyWienerFunction ht (Lp.memLp φ)⟩

/-- The **Paley–Wiener theorem**: every function of `PW_τ` has a density. -/
theorem MemPW.exists_density (hτ : 0 ≤ τ) (hf : MemPW τ f) : ∃ φ : PWDensity τ, pwFun τ φ = f := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  obtain ⟨C, hC⟩ := hf.exp_type
  have hgrowth : ∀ ε > 0, ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B * Real.exp ((Real.pi * τ + ε) * ‖z‖) := by
    refine fun ε hε ↦ ⟨max C 0, fun z ↦ (hC z).trans ?_⟩
    have h1 : Real.pi * τ * |z.im| ≤ (Real.pi * τ + ε) * ‖z‖ :=
      mul_le_mul (by linarith) (abs_im_le_norm z) (abs_nonneg _) (by positivity)
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 h1) (Real.exp_pos _).le
      (le_max_right _ _)
  obtain ⟨φ, hφ, hF⟩ :=
    TauCeti.exists_paleyWienerFunction_of_exp_type ht hf.differentiable hf.memLp hgrowth
  refine ⟨hφ.toLp φ, ?_⟩
  rw [← hF]
  exact TauCeti.paleyWienerFunction_congr_ae_restrict ht hφ.coeFn_toLp

/-- The square of the extended norm as an `ENNReal.ofReal`. -/
private lemma enorm_sq_eq_ofReal (w : ℂ) : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The `L²` norm of a density, as an interval integral. -/
private lemma integral_norm_sq_density (hτ : 0 ≤ τ) (φ : PWDensity τ) :
    ∫ s in -(Real.pi * τ)..(Real.pi * τ), ‖φ s‖ ^ 2 = ‖φ‖ ^ 2 := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  rw [intervalIntegral.integral_of_le (neg_le_self ht), @norm_sq_eq_re_inner ℂ,
    L2.inner_def, ← integral_re (L2.integrable_inner φ φ)]
  simp_rw [← norm_sq_eq_re_inner]

/-- Plancherel's identity. -/
theorem lintegral_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) :
    ∫⁻ x : ℝ, ‖pwFun τ φ x‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi * ‖φ‖ ^ 2) := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  have hmem : MemLp (fun x : ℝ ↦ pwFun τ φ x) 2 volume := (memPW_pwFun hτ φ).memLp
  have hint : Integrable (fun x : ℝ ↦ ‖pwFun τ φ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have h : ∫ x : ℝ, ‖pwFun τ φ x‖ ^ 2 = 2 * Real.pi * ‖φ‖ ^ 2 := by
    rw [← integral_norm_sq_density hτ]
    exact TauCeti.integral_norm_paleyWienerFunction_sq ht (Lp.memLp φ)
  rw [← h, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity)]
  simp_rw [enorm_sq_eq_ofReal]

/-- The pointwise bound of a function of `PW_τ`. -/
theorem norm_pwFun_le (hτ : 0 ≤ τ) (φ : PWDensity τ) (z : ℂ) :
    ‖pwFun τ φ z‖ ≤ √(2 * Real.pi * τ) * ‖φ‖ * Real.exp (Real.pi * τ * |z.im|) := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  have h := TauCeti.norm_paleyWienerFunction_le_sqrt ht (Lp.memLp φ) z
  rwa [integral_norm_sq_density hτ, Real.sqrt_sq (norm_nonneg _), ← mul_assoc 2] at h

/-- The density `s ↦ e^{-isx}` on `(-πτ, πτ)`, which represents the evaluation at `x ∈ ℝ`. -/
def evalVec (τ x : ℝ) : PWDensity τ :=
  MemLp.toLp (fun s : ℝ ↦ exp (-(I * s * x)))
    (MemLp.of_bound (by fun_prop) 1 (.of_forall fun s ↦ by simp [norm_exp]))

/-- The representative of `evalVec`. -/
private lemma coeFn_evalVec (τ x : ℝ) :
    evalVec τ x =ᵐ[volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ))]
      fun s : ℝ ↦ exp (-(I * s * x)) :=
  MemLp.coeFn_toLp _

theorem inner_evalVec (hτ : 0 ≤ τ) (x : ℝ) (φ : PWDensity τ) :
    ⟪evalVec τ x, φ⟫_ℂ = pwFun τ φ x := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  rw [L2.inner_def, pwFun, TauCeti.paleyWienerFunction_def,
    intervalIntegral.integral_of_le (neg_le_self ht)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_evalVec τ x] with s hs
  rw [hs, RCLike.inner_apply, ← exp_conj]
  simp

theorem norm_evalVec_sq (hτ : 0 ≤ τ) (x : ℝ) : ‖evalVec τ x‖ ^ 2 = 2 * Real.pi * τ := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  rw [← integral_norm_sq_density hτ, intervalIntegral.integral_of_le (neg_le_self ht)]
  have h : ∀ᵐ s : ℝ ∂volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ)),
      ‖evalVec τ x s‖ ^ 2 = 1 := by
    filter_upwards [coeFn_evalVec τ x] with s hs
    simp [hs, norm_exp]
  rw [integral_congr_ae h, integral_const, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le (neg_le_self ht), smul_eq_mul, mul_one]
  ring

/-- Orthogonality of the exponentials of the lattice `ℤ / τ`. -/
private lemma pwFun_evalVec_lattice (hτ : 0 < τ) {j k : ℤ} (hjk : j ≠ k) :
    pwFun τ (evalVec τ (k / τ)) ((j / τ : ℝ) : ℂ) = 0 := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
  have hm : (j : ℂ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjk)
  set w : ℂ := I * ((j - k) / τ) with hw
  have hw0 : w ≠ 0 := mul_ne_zero I_ne_zero (div_ne_zero hm hτ')
  have h : pwFun τ (evalVec τ (k / τ)) ((j / τ : ℝ) : ℂ)
      = ∫ s in -(Real.pi * τ)..(Real.pi * τ), exp (w * s) := by
    rw [pwFun, TauCeti.paleyWienerFunction_def,
      intervalIntegral.integral_of_le (neg_le_self ht),
      intervalIntegral.integral_of_le (neg_le_self ht)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_evalVec τ (k / τ)] with s hs
    rw [hs, ← Complex.exp_add, hw]
    congr 1
    push_cast
    ring
  have hper : exp (w * ((Real.pi * τ : ℝ) : ℂ))
      = exp (w * ((-(Real.pi * τ) : ℝ) : ℂ)) := by
    have h2 : w * ((Real.pi * τ : ℝ) : ℂ)
        = w * ((-(Real.pi * τ) : ℝ) : ℂ) + ((j - k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      rw [hw]
      push_cast
      field_simp
      ring
    rw [h2, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h, integral_exp_mul_complex hw0, hper, sub_self, zero_div]

/-- A density whose function vanishes on `ℤ / τ` is zero. -/
private lemma eq_zero_of_pwFun_lattice (hτ : 0 < τ) (φ : PWDensity τ)
    (h : ∀ k : ℤ, pwFun τ φ ((k / τ : ℝ) : ℂ) = 0) : φ = 0 := by
  have hab : -(Real.pi * τ) < Real.pi * τ := neg_lt_self (by positivity)
  have hτ' : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hcoef : ∀ n : ℤ, AddCircle.fourierCoeffOn hab φ n = 0 := by
    intro n
    have h0 := h (-n)
    rw [pwFun, TauCeti.paleyWienerFunction_def] at h0
    rw [AddCircle.fourierCoeffOn_eq_integral]
    refine smul_eq_zero_of_right _ (Eq.trans ?_ h0)
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [AddCircle.fourier_coe_apply, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  have hsum := AddCircle.hasSum_sq_fourierCoeffOn hab (Lp.memLp φ)
  simp only [hcoef, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsum
  have h0 := hsum.unique hasSum_zero
  rw [integral_norm_sq_density hτ.le, smul_eq_mul] at h0
  have h1 : ‖φ‖ ^ 2 = 0 :=
    (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (sub_pos.2 hab).ne')
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

/-- The normalized evaluations at the points of the lattice `ℤ / τ` form a Hilbert basis. -/
theorem exists_latticeBasis (hτ : 0 < τ) :
    ∃ e : HilbertBasis ℤ ℂ (PWDensity τ),
      ∀ k : ℤ, e k = ((√(2 * Real.pi * τ))⁻¹ : ℂ) • evalVec τ (k / τ) := by
  have hT : 0 < 2 * Real.pi * τ := by positivity
  set c : ℂ := ((√(2 * Real.pi * τ))⁻¹ : ℂ) with hc
  set v : ℤ → PWDensity τ := fun k ↦ c • evalVec τ (k / τ) with hv
  have hcc : conj c = c := by rw [hc, map_inv₀, conj_ofReal]
  have hc0 : c ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hT))
  have hc2 : c * c = ((2 * Real.pi * τ : ℝ) : ℂ)⁻¹ := by
    rw [hc, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt hT.le]
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro j k
    have h : ⟪v j, v k⟫_ℂ = c * c * ⟪evalVec τ (j / τ), evalVec τ (k / τ)⟫_ℂ := by
      simp only [hv, inner_smul_left, inner_smul_right, hcc]
      ring
    rw [h, hc2, inner_evalVec hτ.le]
    split_ifs with hjk
    · subst hjk
      rw [← inner_evalVec hτ.le, inner_self_eq_norm_sq_to_K]
      norm_cast
      rw [norm_evalVec_sq hτ.le]
      rw [ofReal_inv]
      exact inv_mul_cancel₀ (ofReal_ne_zero.2 hT.ne')
    · rw [pwFun_evalVec_lattice hτ hjk, mul_zero]
  have hbot : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    refine eq_zero_of_pwFun_lattice hτ φ fun k ↦ ?_
    have h : ⟪v k, φ⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self k)) hφ
    rw [hv, inner_smul_left, hcc, inner_evalVec hτ.le] at h
    exact (mul_eq_zero.1 h).resolve_left hc0
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun k ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

/-! ## Operations on `PW_τ` -/

theorem MemPW.mono (hf : MemPW τ f) (h : τ ≤ d) : MemPW d f := by
  obtain ⟨C, hC⟩ := hf.exp_type
  refine ⟨hf.differentiable, ⟨max C 0, fun z ↦ (hC z).trans ?_⟩, hf.memLp⟩
  refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (le_max_right _ _)
  gcongr

theorem MemPW.add (hf : MemPW τ f) (hg : MemPW τ g) : MemPW τ (f + g) := by
  obtain ⟨C, hC⟩ := hf.exp_type
  obtain ⟨D, hD⟩ := hg.exp_type
  refine ⟨hf.differentiable.add hg.differentiable, ⟨C + D, fun z ↦ ?_⟩, hf.memLp.add hg.memLp⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC z) (hD z))

theorem MemPW.const_smul (hf : MemPW τ f) (c : ℂ) : MemPW τ (c • f) := by
  obtain ⟨C, hC⟩ := hf.exp_type
  refine ⟨hf.differentiable.const_smul c, ⟨‖c‖ * C, fun z ↦ ?_⟩, hf.memLp.const_smul c⟩
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC z) (norm_nonneg _)

theorem MemPW.comp_add_const (hf : MemPW τ f) (x : ℝ) : MemPW τ fun z ↦ f (z + x) := by
  obtain ⟨C, hC⟩ := hf.exp_type
  refine ⟨hf.differentiable.comp (differentiable_id.add_const _), ⟨C, fun z ↦ ?_⟩, ?_⟩
  · simpa using hC (z + x)
  · have h := hf.memLp.comp_measurePreserving (measurePreserving_add_right volume x)
    simpa [Function.comp_def] using h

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
    ∑' k : ℤ, ‖f ((k / d : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal d * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  obtain ⟨φ, hφ⟩ := (hf.mono h).exists_density hd.le
  obtain ⟨e, he⟩ := exists_latticeBasis hd
  have hT : 0 < 2 * Real.pi * d := by positivity
  have hval : ∀ k : ℤ, ‖f ((k / d : ℝ) : ℂ)‖ ^ 2 = 2 * Real.pi * d * ‖⟪e k, φ⟫_ℂ‖ ^ 2 := by
    intro k
    rw [he, inner_smul_left, inner_evalVec hd.le, hφ, norm_mul, RCLike.norm_conj, norm_inv,
      norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hT.le, mul_inv_cancel_left₀ hT.ne']
  have hpar : HasSum (fun k ↦ ‖⟪e k, φ⟫_ℂ‖ ^ 2) (‖φ‖ ^ 2) := by
    have h1 := e.hasSum_inner_mul_inner φ φ
    have h2 : ∀ k, ⟪φ, e k⟫_ℂ * ⟪e k, φ⟫_ℂ = ((‖⟪e k, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      rw [← inner_conj_symm φ, RCLike.conj_mul]
      push_cast
      rfl
    have h3 : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    simp only [h2, h3] at h1
    exact hasSum_ofReal.1 h1
  have hsum := hpar.mul_left (2 * Real.pi * d)
  simp_rw [← hval] at hsum
  have hint := lintegral_pwFun hd.le φ
  rw [hφ] at hint
  simp_rw [hint, enorm_sq_eq_ofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hsum.summable, hsum.tsum_eq,
    ← ENNReal.ofReal_mul hd.le]
  congr 1
  ring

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

/-- The `L²` norm of `f ∈ PW_τ` on a horizontal line. -/
private lemma lintegral_line_le (hτ : 0 ≤ τ) (hf : MemPW τ f) (v : ℝ) :
    ∫⁻ x : ℝ, ‖f (x + v * I)‖ₑ ^ 2
      ≤ ENNReal.ofReal (Real.exp (2 * (Real.pi * τ) * |v|)) * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  have ht : 0 ≤ Real.pi * τ := by positivity
  obtain ⟨φ, rfl⟩ := hf.exists_density hτ
  set μ := volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ))
  set M := Real.exp (Real.pi * τ * |v|) with hM
  have hbound : ∀ᵐ s : ℝ ∂μ, ‖φ s * exp (I * s * (v * I))‖ ≤ M * ‖φ s‖ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    rw [norm_mul, mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h := TauCeti.norm_cexp_I_mul_le (t := Real.pi * τ) (abs_le.2 ⟨hs.1.le, hs.2⟩) (v * I)
    simpa using h
  have hmem : MemLp (fun s : ℝ ↦ φ s * exp (I * s * (v * I))) 2 μ :=
    (Lp.memLp φ).of_le_mul
      ((Lp.memLp φ).aestronglyMeasurable.mul (by fun_prop : Continuous fun s : ℝ ↦
        exp (I * s * (v * I))).aestronglyMeasurable) hbound
  set ψ : PWDensity τ := hmem.toLp _ with hψ
  have hshift : ∀ x : ℝ, pwFun τ φ (x + v * I) = pwFun τ ψ x := by
    intro x
    rw [pwFun, pwFun, TauCeti.paleyWienerFunction_def, TauCeti.paleyWienerFunction_def,
      intervalIntegral.integral_of_le (neg_le_self ht),
      intervalIntegral.integral_of_le (neg_le_self ht)]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with s hs
    rw [← hψ] at hs
    rw [hs, mul_assoc (φ s), ← Complex.exp_add]
    ring_nf
  have hnorm : ‖ψ‖ ≤ M * ‖φ‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hmem.coeFn_toLp, hbound] with s hs hb
    rw [← hψ] at hs
    rwa [hs]
  have hM2 : Real.exp (2 * (Real.pi * τ) * |v|) = M ^ 2 := by
    rw [hM, sq, ← Real.exp_add]
    ring_nf
  simp_rw [hshift]
  rw [lintegral_pwFun hτ, lintegral_pwFun hτ, hM2, ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow] at h2
  nlinarith [Real.pi_pos]

/-- The integral on a disc centred on the real axis is at most the integral on the square around
it. -/
private lemma setLIntegral_ball_le {g : ℂ → ℝ≥0∞} (hg : Measurable g) (a δ : ℝ) :
    ∫⁻ z in ball (a : ℂ) δ, g z
      ≤ ∫⁻ x in Ioo (a - δ) (a + δ), ∫⁻ v in Ioo (-δ) δ, g (x + v * I) := by
  set S : Set (ℝ × ℝ) := Ioo (a - δ) (a + δ) ×ˢ Ioo (-δ) δ
  have hsub : ball (a : ℂ) δ ⊆ measurableEquivRealProd ⁻¹' S := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (abs_re_le_norm (z - a)).trans_lt hz
    have h2 := (abs_im_le_norm (z - a)).trans_lt hz
    rw [sub_re, ofReal_re, abs_lt] at h1
    rw [sub_im, ofReal_im, sub_zero, abs_lt] at h2
    rw [mem_preimage, measurableEquivRealProd_apply]
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
  have hmp := volume_preserving_equiv_real_prod.symm _
  have hm : Measurable fun p : ℝ × ℝ ↦ g (p.1 + p.2 * I) := hg.comp (by fun_prop)
  refine (lintegral_mono_set hsub).trans_eq ?_
  rw [← hmp.setLIntegral_comp_preimage_emb measurableEquivRealProd.symm.measurableEmbedding]
  have hpre : measurableEquivRealProd.symm ⁻¹' (measurableEquivRealProd ⁻¹' S) = S := by
    ext p
    simp only [mem_preimage, MeasurableEquiv.apply_symm_apply]
  have hsymm : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = p.1 + p.2 * I := fun p ↦ by
    apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  simp only [hpre, hsymm]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]

/-- The values of `f ∈ PW_τ` are controlled by the integrals of one function `W` near the points. -/
theorem exists_local_majorant (hτ : 0 ≤ τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f → ∃ W : ℝ → ℝ≥0∞, Measurable W ∧
      ∫⁻ y, W y ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∧
      ∀ a : ℝ, ‖f a‖ₑ ^ 2 ≤ ∫⁻ y in Ioo (a - δ) (a + δ), W y := by
  set c : ℝ := (Real.pi * δ ^ 2)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set E : ℝ := Real.exp (2 * (Real.pi * τ) * δ)
  refine ⟨(c * E * (2 * δ)).toNNReal, fun f hf ↦ ?_⟩
  have hcont : Continuous fun p : ℝ × ℝ ↦ ‖f (p.1 + p.2 * I)‖ₑ ^ 2 :=
    (ENNReal.continuous_pow 2).comp (hf.differentiable.continuous.comp (by fun_prop)).eNorm
  have hmeas : Measurable fun y : ℝ ↦ ∫⁻ v in Ioo (-δ) δ, ‖f (y + v * I)‖ₑ ^ 2 :=
    hcont.measurable.lintegral_prod_right'
  refine ⟨fun y ↦ ENNReal.ofReal c * ∫⁻ v in Ioo (-δ) δ, ‖f (y + v * I)‖ₑ ^ 2,
    hmeas.const_mul _, ?_, fun a ↦ ?_⟩
  · set N := ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2
    have hline : ∀ v ∈ Ioo (-δ) δ, ∫⁻ y : ℝ, ‖f (y + v * I)‖ₑ ^ 2 ≤ ENNReal.ofReal E * N := by
      intro v hv
      refine (lintegral_line_le hτ hf v).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact abs_le.2 ⟨hv.1.le, hv.2.le⟩
    rw [lintegral_const_mul _ hmeas, lintegral_lintegral_swap hcont.measurable.aemeasurable]
    calc ENNReal.ofReal c * ∫⁻ v in Ioo (-δ) δ, ∫⁻ y : ℝ, ‖f (y + v * I)‖ₑ ^ 2
        ≤ ENNReal.ofReal c * ∫⁻ _ in Ioo (-δ) δ, ENNReal.ofReal E * N :=
          mul_le_mul_right (setLIntegral_mono measurable_const hline) _
      _ = ((c * E * (2 * δ)).toNNReal : ℝ≥0∞) * N := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
          change _ = ENNReal.ofReal (c * E * (2 * δ)) * N
          rw [ENNReal.ofReal_mul (mul_nonneg hc0 (Real.exp_pos _).le), ENNReal.ofReal_mul hc0]
          ring
  · have hsub := (hf.differentiable.differentiableOn (s := univ)).analyticOnNhd isOpen_univ
    have h := (hsub.mono (subset_univ (closedBall (a : ℂ) δ))).norm_rpow_le_setAverage_ball hδ
      (p := 2) zero_le_two
    simp only [Real.rpow_two] at h
    have hint : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (ball (a : ℂ) δ) volume :=
      (((hf.differentiable.continuous.norm.pow 2).continuousOn).integrableOn_compact
        (isCompact_closedBall (a : ℂ) δ)).mono_set ball_subset_closedBall
    have hvol : volume.real (ball (a : ℂ) δ) = Real.pi * δ ^ 2 := by
      rw [measureReal_def, Complex.volume_ball]
      simp [hδ.le, mul_comm]
    rw [setAverage_eq, hvol, smul_eq_mul, ← hc] at h
    rw [enorm_sq_eq_ofReal]
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul hc0,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ sq_nonneg _),
      lintegral_const_mul _ hmeas]
    simp_rw [← enorm_sq_eq_ofReal]
    exact mul_le_mul_right (setLIntegral_ball_le (g := fun z ↦ ‖f z‖ₑ ^ 2)
      ((ENNReal.continuous_pow 2).comp hf.differentiable.continuous.eNorm).measurable a δ) _

/-- For a separated sequence, `∑ |f(a)|² ≤ C ∫ |f|²` on `PW_τ`. -/
theorem exists_tsum_le_lintegral (hτ : 0 ≤ τ) (hΛ : IsSeparatedReal Λ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f →
      ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨C, hC⟩ := exists_local_majorant hτ (half_pos hδ)
  refine ⟨C, fun f hf ↦ ?_⟩
  obtain ⟨W, -, hWint, hW⟩ := hC f hf
  refine le_trans ?_ hWint
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hdisj : (s : Set Λ).PairwiseDisjoint
      fun a : Λ ↦ Ioo ((a : ℝ) - δ / 2) ((a : ℝ) + δ / 2) := by
    intro a _ b _ hab
    refine Set.disjoint_left.2 fun y hya hyb ↦ ?_
    have h1 := hsep a a.property b b.property (Subtype.coe_injective.ne hab)
    have h2 : |(a : ℝ) - b| < δ :=
      abs_lt.2 ⟨by linarith [hya.2, hyb.1], by linarith [hya.1, hyb.2]⟩
    linarith
  calc ∑ a ∈ s, ‖f (a : ℝ)‖ₑ ^ 2
      ≤ ∑ a ∈ s, ∫⁻ y in Ioo ((a : ℝ) - δ / 2) ((a : ℝ) + δ / 2), W y :=
        Finset.sum_le_sum fun a _ ↦ hW a
    _ = ∫⁻ y in ⋃ a ∈ s, Ioo ((a : ℝ) - δ / 2) ((a : ℝ) + δ / 2), W y :=
        (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm
    _ ≤ ∫⁻ y, W y := setLIntegral_le_lintegral _ _

/-! ## Uniqueness sets (p. 68) -/

/-- Moving a zero (p. 68): if `f ∈ PW_τ` and `f(α) = 0`, then `f(z) (z - β)/(z - α)` belongs to
`PW_τ` and vanishes at `β`. -/
theorem MemPW.exists_replace_zero (hf : MemPW τ f) {α : ℂ} (hα : f α = 0) (β : ℂ) :
    ∃ g : ℂ → ℂ, MemPW τ g ∧ g β = 0 ∧ ∀ z, z ≠ α → g z = f z * ((z - β) / (z - α)) := by
  set g : ℂ → ℂ := fun z ↦ (z - β) * dslope f α z with hg
  have hds : Differentiable ℂ (dslope f α) := differentiableOn_univ.1
    ((differentiableOn_dslope univ_mem).2 hf.differentiable.differentiableOn)
  have hgd : Differentiable ℂ g := (differentiable_id.sub_const β).mul hds
  have hgz : ∀ z, z ≠ α → g z = f z * ((z - β) / (z - α)) := by
    intro z hz
    simp only [hg]
    rw [dslope_of_ne _ hz, slope_def_field, hα, sub_zero]
    ring
  set A : ℝ := 1 + ‖α - β‖ with hA
  have hA0 : 0 ≤ A := by positivity
  have hfar : ∀ z : ℂ, 1 ≤ ‖z - α‖ → ‖g z‖ ≤ A * ‖f z‖ := by
    intro z hz
    have hz' : z ≠ α := by
      rintro rfl
      norm_num at hz
    have hpos : 0 < ‖z - α‖ := one_pos.trans_le hz
    rw [hgz z hz', norm_mul, mul_comm A, norm_div]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_le_iff₀ hpos, hA]
    have h1 : ‖z - β‖ ≤ ‖z - α‖ + ‖α - β‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    nlinarith [norm_nonneg (α - β)]
  obtain ⟨K, hK⟩ := (isCompact_closedBall α 1).exists_bound_of_continuousOn
    hgd.continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK α (mem_closedBall_self zero_le_one))
  have hnear : ∀ z : ℂ, ‖z - α‖ < 1 → ‖g z‖ ≤ K := fun z hz ↦
    hK z (by rw [mem_closedBall, dist_eq_norm]; exact hz.le)
  refine ⟨g, ⟨hgd, ?_, ?_⟩, by simp [hg], hgz⟩
  · obtain ⟨C, hC⟩ := hf.exp_type
    set M : ℝ := |Real.pi * τ| * (|α.im| + 1)
    refine ⟨A * max C 0 + K * Real.exp M, fun z ↦ ?_⟩
    have hE := Real.exp_pos (Real.pi * τ * |z.im|)
    rw [add_mul]
    rcases le_or_gt 1 ‖z - α‖ with hz | hz
    · have h1 : ‖f z‖ ≤ max C 0 * Real.exp (Real.pi * τ * |z.im|) :=
        (hC z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE.le)
      refine (hfar z hz).trans (le_add_of_le_of_nonneg ?_ (by positivity))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hA0
    · refine (hnear z hz).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      have him : |z.im| ≤ |α.im| + 1 := by
        have h1 := (abs_im_le_norm (z - α)).trans hz.le
        rw [sub_im] at h1
        linarith [abs_sub_abs_le_abs_sub z.im α.im]
      have h2 : 0 ≤ M + Real.pi * τ * |z.im| := by
        have h3 : abs (Real.pi * τ * |z.im|) ≤ M := by
          rw [abs_mul, abs_abs]
          exact mul_le_mul_of_nonneg_left him (abs_nonneg _)
        linarith [neg_abs_le (Real.pi * τ * |z.im|)]
      rw [mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hK0 (Real.one_le_exp h2)
  · have hmaj : MemLp (fun x : ℝ ↦ A * ‖f x‖
        + (Icc (α.re - 1) (α.re + 1)).indicator (fun _ ↦ K) x) 2 volume :=
      (hf.memLp.norm.const_mul A).add
        (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet K
          (Or.inr measure_Icc_lt_top.ne))
    refine hmaj.mono'
      (hgd.continuous.comp continuous_ofReal).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hind : 0 ≤ (Icc (α.re - 1) (α.re + 1)).indicator (fun _ ↦ K) x :=
      indicator_nonneg (fun _ _ ↦ hK0) _
    rcases le_or_gt 1 ‖(x : ℂ) - α‖ with hx | hx
    · exact (hfar _ hx).trans (le_add_of_nonneg_right hind)
    · have h1 := (abs_re_le_norm ((x : ℂ) - α)).trans hx.le
      rw [sub_re, ofReal_re, abs_le] at h1
      have hmem : x ∈ Icc (α.re - 1) (α.re + 1) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      rw [indicator_of_mem hmem]
      exact (hnear _ hx).trans (le_add_of_nonneg_left (by positivity))

/-- Moving finitely many zeros, when the old and the new points are disjoint. -/
private lemma not_isUniquenessPW_move (F : Finset ℝ) :
    ∀ (G : Finset ℝ) (Λ : Set ℝ), F.card = G.card → Disjoint F G → Disjoint Λ F →
      Disjoint Λ G → ¬ IsUniquenessPW τ (Λ ∪ F) → ¬ IsUniquenessPW τ (Λ ∪ G) := by
  induction F using Finset.induction with
  | empty =>
    intro G Λ hcard _ _ _ h
    rw [Finset.card_empty, eq_comm, Finset.card_eq_zero] at hcard
    rwa [hcard]
  | insert α F hα ih =>
    intro G Λ hcard hFG hF hG h
    obtain ⟨β, hβ⟩ : G.Nonempty := by
      rw [← Finset.card_pos, ← hcard, Finset.card_insert_of_notMem hα]
      exact Nat.succ_pos _
    rw [Finset.disjoint_insert_left] at hFG
    rw [Finset.coe_insert, disjoint_insert_right] at hF
    have hαβ : α ≠ β := fun e ↦ hFG.1 (e ▸ hβ)
    have hβF : β ∉ F := fun hm ↦ Finset.disjoint_left.1 hFG.2 hm hβ
    have hβΛ : β ∉ Λ := fun hm ↦ disjoint_left.1 hG hm (Finset.mem_coe.2 hβ)
    obtain ⟨f, hf, hzero, hf0⟩ :
        ∃ f : ℂ → ℂ, MemPW τ f ∧ (∀ a ∈ Λ ∪ ↑(insert α F), f a = 0) ∧ f ≠ 0 := by
      simpa only [IsUniquenessPW, not_forall, exists_prop] using h
    have hfα : f α = 0 := hzero α (Or.inr (Finset.mem_coe.2 (Finset.mem_insert_self _ _)))
    obtain ⟨g, hg, hgβ, hgz⟩ := hf.exists_replace_zero hfα (β : ℂ)
    have hg0 : g ≠ 0 := by
      intro h0
      refine hf0 (Continuous.ext_on ((toFinite {(α : ℂ), (β : ℂ)}).countable.dense_compl ℂ)
        hf.differentiable.continuous continuous_const fun z hz ↦ ?_)
      rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
      have h1 := hgz z hz.1
      rw [h0, Pi.zero_apply, eq_comm, mul_eq_zero] at h1
      exact h1.resolve_right (div_ne_zero (sub_ne_zero.2 hz.2) (sub_ne_zero.2 hz.1))
    have hnot : ¬ IsUniquenessPW τ (insert β Λ ∪ ↑F) := by
      intro hu
      refine hg0 (hu g hg fun a ha ↦ ?_)
      rcases eq_or_ne a β with rfl | haβ
      · exact hgβ
      have ha' : a ∈ Λ ∨ a ∈ F := by
        rcases ha with ha | ha
        · exact Or.inl (ha.resolve_left haβ)
        · exact Or.inr ha
      have haα : a ≠ α := by
        rintro rfl
        exact ha'.elim hF.1 hα
      rw [hgz a (ofReal_injective.ne haα),
        hzero a (ha'.imp_right fun hm ↦ Finset.mem_coe.2 (Finset.mem_insert_of_mem hm)),
        zero_mul]
    have hres := ih (G.erase β) (insert β Λ)
      (by rw [Finset.card_erase_of_mem hβ, ← hcard, Finset.card_insert_of_notMem hα,
        Nat.add_sub_cancel])
      (hFG.2.mono_right (Finset.erase_subset _ _))
      (disjoint_insert_left.2 ⟨fun hm ↦ hβF hm, hF.2⟩)
      (disjoint_insert_left.2
        ⟨by simp, hG.mono_right (Finset.coe_subset.2 (Finset.erase_subset _ _))⟩) hnot
    have hset : insert β Λ ∪ ↑(G.erase β) = Λ ∪ (G : Set ℝ) := by
      rw [insert_union, ← union_insert, ← Finset.coe_insert, Finset.insert_erase hβ]
    rwa [hset] at hres

/-- A finite number of points of `Λ` can be moved without changing the uniqueness problem (p. 68).
-/
theorem isUniquenessPW_union_iff {F G : Finset ℝ} (hFG : F.card = G.card)
    (hF : Disjoint Λ F) (hG : Disjoint Λ G) :
    IsUniquenessPW τ (Λ ∪ F) ↔ IsUniquenessPW τ (Λ ∪ G) := by
  have key : ∀ F G : Finset ℝ, F.card = G.card → Disjoint Λ F → Disjoint Λ G →
      IsUniquenessPW τ (Λ ∪ G) → IsUniquenessPW τ (Λ ∪ F) := by
    intro F G hFG hF hG
    have hsplit : ∀ A B : Finset ℝ, Λ ∪ A = (Λ ∪ ↑(A ∩ B)) ∪ ↑(A \ B) := by
      intro A B
      rw [union_assoc, ← Finset.coe_union, Finset.union_comm (A ∩ B), Finset.sdiff_union_inter]
    have hdisj : ∀ A B : Finset ℝ, Disjoint Λ A → Disjoint (Λ ∪ ↑(A ∩ B)) ↑(A \ B) := by
      intro A B hA
      refine Disjoint.union_left (hA.mono_right (Finset.coe_subset.2 Finset.sdiff_subset)) ?_
      exact Finset.disjoint_coe.2 (Finset.disjoint_sdiff_inter A B).symm
    have hcard : (F \ G).card = (G \ F).card := Finset.card_sdiff_comm hFG
    have hFG' : Disjoint (F \ G) (G \ F) := disjoint_sdiff_sdiff
    rw [hsplit F G, hsplit G F, Finset.inter_comm G F]
    intro huniq
    by_contra hnot
    have h2 := hdisj G F hG
    rw [Finset.inter_comm G F] at h2
    exact not_isUniquenessPW_move (F \ G) (G \ F) _ hcard hFG' (hdisj F G hF) h2 hnot huniq
  exact ⟨key G F hFG.symm hG hF, key F G hFG hF hG⟩

/-- A set with a finite accumulation point is a uniqueness set (p. 68). -/
theorem isUniquenessPW_of_accPt {x : ℝ} (h : AccPt x (𝓟 Λ)) : IsUniquenessPW τ Λ := by
  intro f hf hzero
  have han : AnalyticOnNhd ℂ f univ :=
    (hf.differentiable.differentiableOn).analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ y in 𝓝[≠] x, y ∈ Λ := accPt_iff_frequently_nhdsNE.1 h
  have ht : Tendsto (fun y : ℝ ↦ (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun y hy ↦ ofReal_injective.ne hy⟩
  have hfreq' : ∃ᶠ z in 𝓝[≠] (x : ℂ), f z = 0 :=
    ht.frequently (hfreq.mono fun y hy ↦ hzero y hy)
  exact han.eq_of_frequently_eq analyticOnNhd_const hfreq'

/-- A finite set is not a uniqueness set (p. 68). -/
theorem not_isUniquenessPW_of_finite (hτ : 0 < τ) (hΛ : Λ.Finite) : ¬ IsUniquenessPW τ Λ := by
  intro h
  obtain ⟨s, hs, hs0, hsk⟩ := exists_sinc hτ
  set S : Set ℝ := range (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / τ)
  have hSinf : S.Infinite := by
    refine infinite_range_of_injective fun m n e ↦ ?_
    rw [div_left_inj₀ hτ.ne', Nat.cast_inj] at e
    exact Nat.succ_injective e
  obtain ⟨G, hG, hGcard⟩ := (hSinf.sdiff hΛ).exists_subset_card_eq hΛ.toFinset.card
  have hu : IsUniquenessPW τ (∅ ∪ ↑hΛ.toFinset) := by simpa using h
  rw [isUniquenessPW_union_iff hGcard.symm (empty_disjoint _) (empty_disjoint _),
    empty_union] at hu
  have hs00 : s = 0 := by
    refine hu s hs fun a ha ↦ ?_
    obtain ⟨⟨n, rfl⟩, -⟩ := hG ha
    have h1 := hsk ((n + 1 : ℕ) : ℤ) (by positivity)
    rwa [Int.cast_natCast] at h1
  rw [hs00] at hs0
  exact zero_ne_one hs0

end DHM

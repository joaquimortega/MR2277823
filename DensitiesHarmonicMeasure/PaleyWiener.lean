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

theorem pwFun_add (hτ : 0 ≤ τ) (φ ψ : PWDensity τ) : pwFun τ (φ + ψ) = pwFun τ φ + pwFun τ ψ := by
  sorry

theorem pwFun_smul (hτ : 0 ≤ τ) (c : ℂ) (φ : PWDensity τ) : pwFun τ (c • φ) = c • pwFun τ φ := by
  sorry

/-- The functions with a density in `L²(-πτ, πτ)` belong to `PW_τ`. -/
theorem memPW_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) : MemPW τ (pwFun τ φ) := by
  sorry

/-- The **Paley–Wiener theorem**: every function of `PW_τ` has a density. -/
theorem MemPW.exists_density (hτ : 0 ≤ τ) (hf : MemPW τ f) : ∃ φ : PWDensity τ, pwFun τ φ = f := by
  sorry

/-- Plancherel's identity. -/
theorem lintegral_pwFun (hτ : 0 ≤ τ) (φ : PWDensity τ) :
    ∫⁻ x : ℝ, ‖pwFun τ φ x‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi * ‖φ‖ ^ 2) := by
  sorry

/-- The pointwise bound of a function of `PW_τ`. -/
theorem norm_pwFun_le (hτ : 0 ≤ τ) (φ : PWDensity τ) (z : ℂ) :
    ‖pwFun τ φ z‖ ≤ √(2 * Real.pi * τ) * ‖φ‖ * Real.exp (Real.pi * τ * |z.im|) := by
  sorry

/-- The density `s ↦ e^{-isx}` on `(-πτ, πτ)`, which represents the evaluation at `x ∈ ℝ`. -/
def evalVec (τ x : ℝ) : PWDensity τ :=
  MemLp.toLp (fun s : ℝ ↦ exp (-(I * s * x)))
    (MemLp.of_bound (by fun_prop) 1 (.of_forall fun s ↦ by simp [norm_exp]))

theorem inner_evalVec (hτ : 0 ≤ τ) (x : ℝ) (φ : PWDensity τ) :
    ⟪evalVec τ x, φ⟫_ℂ = pwFun τ φ x := by
  sorry

theorem norm_evalVec_sq (hτ : 0 ≤ τ) (x : ℝ) : ‖evalVec τ x‖ ^ 2 = 2 * Real.pi * τ := by
  sorry

/-- The normalized evaluations at the points of the lattice `ℤ / τ` form a Hilbert basis. -/
theorem exists_latticeBasis (hτ : 0 < τ) :
    ∃ e : HilbertBasis ℤ ℂ (PWDensity τ),
      ∀ k : ℤ, e k = ((√(2 * Real.pi * τ))⁻¹ : ℂ) • evalVec τ (k / τ) := by
  sorry

/-! ## Operations on `PW_τ` -/

theorem MemPW.mono (hf : MemPW τ f) (h : τ ≤ d) : MemPW d f := by
  sorry

theorem MemPW.add (hf : MemPW τ f) (hg : MemPW τ g) : MemPW τ (f + g) := by
  sorry

theorem MemPW.const_smul (hf : MemPW τ f) (c : ℂ) : MemPW τ (c • f) := by
  sorry

theorem MemPW.comp_add_const (hf : MemPW τ f) (x : ℝ) : MemPW τ fun z ↦ f (z + x) := by
  sorry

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
  sorry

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
      ∀ a : ℝ, ‖f a‖ₑ ^ 2 ≤ ∫⁻ y in Ioo (a - δ) (a + δ), W y := by
  sorry

/-- For a separated sequence, `∑ |f(a)|² ≤ C ∫ |f|²` on `PW_τ`. -/
theorem exists_tsum_le_lintegral (hτ : 0 ≤ τ) (hΛ : IsSeparatedReal Λ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f →
      ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 := by
  sorry

/-! ## Uniqueness sets (p. 68) -/

/-- Moving a zero (p. 68): if `f ∈ PW_τ` and `f(α) = 0`, then `f(z) (z - β)/(z - α)` belongs to
`PW_τ` and vanishes at `β`. -/
theorem MemPW.exists_replace_zero (hf : MemPW τ f) {α : ℂ} (hα : f α = 0) (β : ℂ) :
    ∃ g : ℂ → ℂ, MemPW τ g ∧ g β = 0 ∧ ∀ z, z ≠ α → g z = f z * ((z - β) / (z - α)) := by
  sorry

/-- A finite number of points of `Λ` can be moved without changing the uniqueness problem (p. 68).
-/
theorem isUniquenessPW_union_iff {F G : Finset ℝ} (hFG : F.card = G.card)
    (hF : Disjoint Λ F) (hG : Disjoint Λ G) :
    IsUniquenessPW τ (Λ ∪ F) ↔ IsUniquenessPW τ (Λ ∪ G) := by
  sorry

/-- A set with a finite accumulation point is a uniqueness set (p. 68). -/
theorem isUniquenessPW_of_accPt {x : ℝ} (h : AccPt x (𝓟 Λ)) : IsUniquenessPW τ Λ := by
  sorry

/-- A finite set is not a uniqueness set (p. 68). -/
theorem not_isUniquenessPW_of_finite (hτ : 0 < τ) (hΛ : Λ.Finite) : ¬ IsUniquenessPW τ Λ := by
  sorry

end DHM

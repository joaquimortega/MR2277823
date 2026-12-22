/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Bergman
public import DensitiesHarmonicMeasure.BeurlingMalliavin
public import DensitiesHarmonicMeasure.GarnettGehringJones
public import DensitiesHarmonicMeasure.Interpolation
public import DensitiesHarmonicMeasure.Korenblum
public import DensitiesHarmonicMeasure.Sampling
public import HarmonicMeasureDensities.HarmonicDensity

/-!
# Theorem 3.2 and the constants of Theorems 2.1–2.3 (M13)

Theorem 3.2 is the main theorem of the companion formalization `HMD`. The theorems
`…_printed_false` show that the constants of Theorems 2.1–2.3 do not agree with the definition of
`PW_τ` printed in the paper, `|f(z)| ≤ C e^{τ |Im z|}`; in our normalization that space is
`PW_{τ/π}`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {τ : ℝ}

/-- **Theorem 3.2** (Ortega-Cerdà, Seip). For a separated sequence `Λ` in `𝔻`,
`D⁻_S(Λ) = D⁻_h(Λ)` and `D⁺_S(Λ) = D⁺_h(Λ)`. -/
theorem theorem3_2 {Λ : Set ℂ} (hΛ : HMD.IsSeparatedSeq Λ) :
    HMD.lowerDensity Λ = HMD.lowerHarmonicDensity Λ ∧
      HMD.upperDensity Λ = HMD.upperHarmonicDensity Λ :=
  HMD.theorem3_1 hΛ

/-- The densities defined by harmonic measure are positive when `Λ` is uniformly dense (p. 74). -/
theorem harmonicDensity_pos {Λ : Set ℂ} (hΛ : HMD.IsUniformlyDense Λ) :
    0 < HMD.lowerHarmonicDensity Λ ∧ 0 < HMD.upperHarmonicDensity Λ := by
  obtain ⟨h1, h2⟩ := theorem3_2 hΛ.toIsSeparatedSeq
  have h := (HMD.lowerDensity_pos_iff hΛ.toIsSeparatedSeq).2 hΛ
  rw [← h1, ← h2]
  exact ⟨h, h.trans_le (HMD.lowerDensity_le_upperDensity Λ)⟩

/-- A function of `PW_d` that vanishes on the lattice `ℤ / d` is zero. -/
private theorem isUniquenessPW_lattice {d : ℝ} (hd : 0 < d) :
    IsUniquenessPW d (range fun k : ℤ ↦ (k : ℝ) / d) := by
  intro f hf h0
  have hsum := hf.tsum_lattice hd le_rfl
  have hz : ∀ k : ℤ, f ((k / d : ℝ) : ℂ) = 0 := fun k ↦ h0 _ (mem_range_self k)
  simp only [hz, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at hsum
  have hint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 = 0 :=
    (mul_eq_zero.1 hsum.symm).resolve_left (ENNReal.ofReal_pos.2 hd).ne'
  have hcont : Continuous fun x : ℝ ↦ f x :=
    hf.differentiable.continuous.comp continuous_ofReal
  rw [lintegral_eq_zero_iff (hcont.measurable.eNorm.pow_const 2)] at hint
  have hae : (fun x : ℝ ↦ f x) =ᵐ[volume] fun _ ↦ 0 := by
    filter_upwards [hint] with x hx
    simpa using hx
  have hR : (fun x : ℝ ↦ f x) = fun _ ↦ 0 :=
    (hcont.ae_eq_iff_eq volume continuous_const).1 hae
  have hacc : AccPt (0 : ℝ) (𝓟 univ) := by
    rw [accPt_principal_iff_nhdsWithin, ← compl_eq_univ_sdiff]
    infer_instance
  exact isUniquenessPW_of_accPt hacc f hf fun a _ ↦ congrFun hR a

/-- The lattice `ℤ / d` is a sampling sequence for `PW_d`. -/
private theorem isSamplingPW_lattice {d : ℝ} (hd : 0 < d) :
    IsSamplingPW d (range fun k : ℤ ↦ (k : ℝ) / d) := by
  refine ⟨(max d d⁻¹).toNNReal, fun f hf ↦ ?_⟩
  have hinj : Function.Injective fun k : ℤ ↦ (k : ℝ) / d := fun a b hab ↦ by
    exact_mod_cast (div_left_inj₀ hd.ne').1 hab
  rw [tsum_range (fun a : ℝ ↦ ‖f a‖ₑ ^ 2) hinj, hf.tsum_lattice hd le_rfl]
  change ENNReal.ofReal d * _ ≤ ENNReal.ofReal (max d d⁻¹) * _ ∧
    _ ≤ ENNReal.ofReal (max d d⁻¹) * (ENNReal.ofReal d * _)
  constructor
  · gcongr
    exact le_max_left _ _
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (le_max_of_le_left hd.le)]
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    calc (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd.ne').symm
      _ ≤ max d d⁻¹ * d := by gcongr; exact le_max_right _ _

/-- The second half of Theorem 2.1 is false with the printed definition of `PW_τ`: there is a
uniqueness set with `D_BM(Λ) < 2τ`. -/
theorem theorem2_1_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsUniquenessPW (τ / Real.pi) Λ ∧
      bmDensity Λ < ENNReal.ofReal (2 * τ) := by
  have hd : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  refine ⟨_, isSeparatedReal_lattice hd, isUniquenessPW_lattice hd, ?_⟩
  rw [bmDensity_lattice hd, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have := div_lt_self hτ (one_lt_two.trans_le Real.two_le_pi)
  linarith

/-- The second half of Theorem 2.2 is false with the printed definition of `PW_τ`: there is a
sampling sequence with `D⁻_BN(Λ) < τ`. -/
theorem theorem2_2_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsSamplingPW (τ / Real.pi) Λ ∧
      bnLowerDensity Λ < ENNReal.ofReal τ := by
  have hd : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  refine ⟨_, isSeparatedReal_lattice hd, isSamplingPW_lattice hd, ?_⟩
  rw [(bnDensity_lattice hd).1, ENNReal.ofReal_lt_ofReal_iff hτ]
  exact div_lt_self hτ (one_lt_two.trans_le Real.two_le_pi)

/-- The first half of Theorem 2.3 is false with the printed definition of `PW_τ`: there is a
sequence with `D⁺_BN(Λ) < τ` that is not interpolating. -/
theorem theorem2_3_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ bnUpperDensity Λ < ENNReal.ofReal τ ∧
      ¬ IsInterpolatingPW (τ / Real.pi) Λ := by
  have hd : 0 < τ / Real.pi := div_pos hτ Real.pi_pos
  have hdτ : τ / Real.pi < τ := div_lt_self hτ (one_lt_two.trans_le Real.two_le_pi)
  obtain ⟨D, hdD, hDτ⟩ := exists_between hdτ
  have hD0 : 0 < D := hd.trans hdD
  refine ⟨_, isSeparatedReal_lattice hD0, ?_, fun h ↦ ?_⟩
  · rwa [(bnDensity_lattice hD0).2, ENNReal.ofReal_lt_ofReal_iff hτ]
  · have := bnUpperDensity_le_of_isInterpolatingPW hd (isSeparatedReal_lattice hD0) h
    rw [(bnDensity_lattice hD0).2, ENNReal.ofReal_le_ofReal_iff hd.le] at this
    exact hdD.not_ge this

end DHM

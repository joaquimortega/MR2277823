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
      HMD.upperDensity Λ = HMD.upperHarmonicDensity Λ := by
  sorry

/-- The densities defined by harmonic measure are positive when `Λ` is uniformly dense (p. 74). -/
theorem harmonicDensity_pos {Λ : Set ℂ} (hΛ : HMD.IsUniformlyDense Λ) :
    0 < HMD.lowerHarmonicDensity Λ ∧ 0 < HMD.upperHarmonicDensity Λ := by
  sorry

/-- The second half of Theorem 2.1 is false with the printed definition of `PW_τ`: there is a
uniqueness set with `D_BM(Λ) < 2τ`. -/
theorem theorem2_1_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsUniquenessPW (τ / Real.pi) Λ ∧
      bmDensity Λ < ENNReal.ofReal (2 * τ) := by
  sorry

/-- The second half of Theorem 2.2 is false with the printed definition of `PW_τ`: there is a
sampling sequence with `D⁻_BN(Λ) < τ`. -/
theorem theorem2_2_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsSamplingPW (τ / Real.pi) Λ ∧
      bnLowerDensity Λ < ENNReal.ofReal τ := by
  sorry

/-- The first half of Theorem 2.3 is false with the printed definition of `PW_τ`: there is a
sequence with `D⁺_BN(Λ) < τ` that is not interpolating. -/
theorem theorem2_3_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ bnUpperDensity Λ < ENNReal.ofReal τ ∧
      ¬ IsInterpolatingPW (τ / Real.pi) Λ := by
  sorry

end DHM

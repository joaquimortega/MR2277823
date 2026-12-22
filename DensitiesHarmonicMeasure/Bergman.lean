/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import HarmonicMeasureDensities.HarmonicDensity
public import TauCeti.Analysis.Complex.JensenFormula

/-!
# Interpolation in the Bergman space (M09)

The necessary condition `D⁺_S(Λ) ≤ τ` of Theorem 2.4, from the open mapping theorem and Jensen's
formula. With Theorem 3.2 it gives `D⁺_h(Λ) ≤ τ`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {τ : ℝ}

/-- The mean value bound on the disk `D(z, (1 - |z|)/2)`, with the weight of `B_τ`. -/
theorem exists_enorm_sq_le_setLIntegral (τ : ℝ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤
        C * ∫⁻ w in ball z ((1 - ‖z‖) / 2),
          ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 1)) := by
  sorry

/-- The mean value bound: `|f(z)|² ≤ C (1 - |z|)^{-(2τ+1)} ‖f‖²` in `B_τ`. -/
theorem exists_enorm_sq_le_bergman (τ : ℝ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻,
      ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ + 1)) ≤ C * bergmanNormSq τ f := by
  sorry

/-- If `Λ` is interpolating for `B_τ`, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions
with `‖f‖² ≤ C (1 - |b|)^{2τ+1}` (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingBergman (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ f : ℂ → ℂ, MemBergman τ f ∧ f b = 1 ∧
      (∀ a ∈ Λ, a ≠ b → f a = 0) ∧
      bergmanNormSq τ f ≤ ENNReal.ofReal (C * (1 - ‖b‖) ^ (2 * τ + 1)) := by
  sorry

/-- Jensen's formula in invariant form: for an interpolating sequence the sums
`∑ log (s / ρ(a, b))` over the points at distance less than `s` from a point `b` of the sequence are
at most `τ log (1/(1 - s)) + C`. -/
theorem exists_sum_log_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : Λ ⊆ 𝔻)
    (h : IsInterpolatingBergman τ Λ) :
    ∃ C : ℝ, ∀ b ∈ Λ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ a ≠ b ∧ HMD.rho a b < s) →
      ∑ a ∈ F, Real.log (s / HMD.rho a b) ≤ τ * Real.log (1 / (1 - s)) + C := by
  sorry

/-- **Theorem 2.4**, a part of the necessity: if the separated sequence `Λ` is interpolating for
`B_τ`, then `D⁺_S(Λ) ≤ τ`. (The theorem of Seip says that `D⁺_S(Λ) < τ`, and that this is
sufficient.) -/
theorem upperDensity_le_of_isInterpolatingBergman (hτ : 0 < τ) (hΛ : HMD.IsSeparatedSeq Λ)
    (h : IsInterpolatingBergman τ Λ) : HMD.upperDensity Λ ≤ ENNReal.ofReal τ := by
  sorry

/-- The same condition in terms of harmonic measure: if the separated sequence `Λ` is interpolating
for `B_τ`, then `D⁺_h(Λ) ≤ τ`. -/
theorem upperHarmonicDensity_le_of_isInterpolatingBergman (hτ : 0 < τ)
    (hΛ : HMD.IsSeparatedSeq Λ) (h : IsInterpolatingBergman τ Λ) :
    HMD.upperHarmonicDensity Λ ≤ ENNReal.ofReal τ := by
  sorry

end DHM

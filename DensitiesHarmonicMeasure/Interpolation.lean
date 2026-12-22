/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.HilbertLemmas
public import DensitiesHarmonicMeasure.Lagrange
public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener

/-!
# Interpolation in the Paley–Wiener space: Theorem 2.3 (M06)
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DHM

variable {Λ : Set ℝ} {τ : ℝ}

/-- The sufficient condition of Theorem 2.3. -/
theorem isInterpolatingPW_of_bnUpperDensity_lt (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : IsInterpolatingPW τ Λ := by
  sorry

/-- If `Λ` is interpolating, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions with
uniformly bounded norms (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingPW (hτ : 0 < τ) (h : IsInterpolatingPW τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ φ : PWDensity τ, ‖φ‖ ≤ C ∧ pwFun τ φ b = 1 ∧
      ∀ a ∈ Λ, a ≠ b → pwFun τ φ a = 0 := by
  sorry

/-- The necessary condition of Theorem 2.3. -/
theorem bnUpperDensity_le_of_isInterpolatingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsInterpolatingPW τ Λ) : bnUpperDensity Λ ≤ ENNReal.ofReal τ := by
  sorry

/-- **Theorem 2.3** (Beurling). Let `Λ` be a separated real sequence. If `D⁺_BN(Λ) < τ`, then `Λ` is
an interpolating sequence for `PW_τ`; if `Λ` is an interpolating sequence for `PW_τ`, then
`D⁺_BN(Λ) ≤ τ`. -/
theorem theorem2_3 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (bnUpperDensity Λ < ENNReal.ofReal τ → IsInterpolatingPW τ Λ) ∧
      (IsInterpolatingPW τ Λ → bnUpperDensity Λ ≤ ENNReal.ofReal τ) := by
  sorry

/-- A separated sequence with `D⁺_BN(Λ) < τ` is not a uniqueness set for `PW_τ`. -/
theorem not_isUniquenessPW_of_bnUpperDensity_lt (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : ¬ IsUniquenessPW τ Λ := by
  sorry

end DHM

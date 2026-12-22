/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Bernstein
public import DensitiesHarmonicMeasure.HilbertLemmas

/-!
# Sampling in the Paley–Wiener space: Theorem 2.2 (M08)
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DHM

variable {Λ : Set ℝ} {τ : ℝ}

/-- The sufficient condition of Theorem 2.2. -/
theorem isSamplingPW_of_lt_bnLowerDensity (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal τ < bnLowerDensity Λ) : IsSamplingPW τ Λ := by
  sorry

/-- If `Λ` is a sampling sequence, a function of the unit ball of `PW_τ` that vanishes on a long
part of `Λ` around `x` is small at `x`, uniformly in `x`. -/
theorem exists_radius_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℝ) (φ : PWDensity τ), ‖φ‖ ≤ 1 →
      (∀ a ∈ Λ, |a - x| ≤ R → pwFun τ φ a = 0) → ‖pwFun τ φ x‖ ≤ ε := by
  sorry

/-- The necessary condition of Theorem 2.2. -/
theorem le_bnLowerDensity_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) : ENNReal.ofReal τ ≤ bnLowerDensity Λ := by
  sorry

/-- **Theorem 2.2** (Beurling). Let `Λ` be a separated real sequence. If `D⁻_BN(Λ) > τ`, then `Λ` is
a sampling sequence for `PW_τ`; if `Λ` is a sampling sequence for `PW_τ`, then `D⁻_BN(Λ) ≥ τ`. -/
theorem theorem2_2 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (ENNReal.ofReal τ < bnLowerDensity Λ → IsSamplingPW τ Λ) ∧
      (IsSamplingPW τ Λ → ENNReal.ofReal τ ≤ bnLowerDensity Λ) := by
  sorry

end DHM

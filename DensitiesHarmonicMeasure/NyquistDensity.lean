/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs

/-!
# The Beurling–Nyquist densities (M03)

The densities are limits, the extrema in their definition are attained, and a separated sequence
can be compared with a lattice: this is how the densities are used in the proofs of Theorems 2.2
and 2.3.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {D r : ℝ}

/-- The infimum in `lowerCount` is a minimum. -/
theorem exists_eq_lowerCount (Λ : Set ℝ) (r : ℝ) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = lowerCount Λ r := by
  sorry

/-- For a separated sequence the supremum in `upperCount` is a maximum. -/
theorem exists_eq_upperCount (hΛ : IsSeparatedReal Λ) (hr : 0 < r) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = upperCount Λ r := by
  sorry

/-- The limit in the definition of `D⁻_BN` exists. -/
theorem tendsto_lowerCount (Λ : Set ℝ) :
    Tendsto (lowerCount Λ) atTop (𝓝 (bnLowerDensity Λ)) := by
  sorry

/-- The limit in the definition of `D⁺_BN` exists. -/
theorem tendsto_upperCount (Λ : Set ℝ) :
    Tendsto (upperCount Λ) atTop (𝓝 (bnUpperDensity Λ)) := by
  sorry

theorem bnLowerDensity_le_bnUpperDensity (Λ : Set ℝ) : bnLowerDensity Λ ≤ bnUpperDensity Λ := by
  sorry

theorem bnUpperDensity_lt_top (hΛ : IsSeparatedReal Λ) : bnUpperDensity Λ < ∞ := by
  sorry

/-- An upper bound for the counts gives an upper bound for `D⁺_BN`. -/
theorem bnUpperDensity_le_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (D * r + C)) :
    bnUpperDensity Λ ≤ ENNReal.ofReal D := by
  sorry

/-- A lower bound for the counts gives a lower bound for `D⁻_BN`. -/
theorem le_bnLowerDensity_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ENNReal.ofReal (D * r - C) ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)) :
    ENNReal.ofReal D ≤ bnLowerDensity Λ := by
  sorry

/-- The number of points of the lattice `ℤ / D` in an interval. -/
theorem abs_ncard_lattice_sub_le (hD : 0 < D) (hr : 0 < r) (x : ℝ) :
    |((range fun k : ℤ ↦ (k : ℝ) / D) ∩ Ioo x (r + x)).ncard - D * r| ≤ 1 := by
  sorry

theorem isSeparatedReal_lattice (hD : 0 < D) :
    IsSeparatedReal (range fun k : ℤ ↦ (k : ℝ) / D) := by
  sorry

/-- The lattice `ℤ / D` has density `D`. -/
theorem bnDensity_lattice (hD : 0 < D) :
    bnLowerDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D ∧
      bnUpperDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D := by
  sorry

/-- If `D⁺_BN(Λ) < D`, then, seen from each of its points `b`, the sequence is contained in a
sequence `γ` at bounded distance from the lattice `ℤ / D`, with `γ 0 = 0` and no other point near
`0`. -/
theorem exists_enumeration_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ) (hD : 0 < D)
    (h : bnUpperDensity Λ < ENNReal.ofReal D) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ b ∈ Λ, ∃ γ : ℤ → ℝ, γ 0 = 0 ∧ (∀ k, |γ k - k / D| ≤ L) ∧
      (∀ k, k ≠ 0 → δ ≤ |γ k|) ∧ ∀ a ∈ Λ, a ≠ b → ∃ k, k ≠ 0 ∧ γ k = a - b := by
  sorry

/-- If `D < D⁻_BN(Λ)`, then, seen from any point `x`, the sequence contains a sequence `γ` at
bounded distance from the lattice `ℤ / D`. -/
theorem exists_enumeration_of_lt_bnLowerDensity (hD : 0 < D)
    (h : ENNReal.ofReal D < bnLowerDensity Λ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, ∃ γ : ℤ → ℝ, Function.Injective γ ∧ (∀ k, x + γ k ∈ Λ) ∧
      ∀ k, |γ k - k / D| ≤ L := by
  sorry

end DHM

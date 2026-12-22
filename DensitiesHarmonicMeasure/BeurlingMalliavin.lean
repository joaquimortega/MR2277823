/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener

/-!
# The Beurling–Malliavin density (M04)

The elementary properties of the density of Section 2.1, with the size `∑ (b_k - a_k)²/(1 + a_k)²`,
and the reason why the printed size `∑ (b_k - a_k)²/a_k²` cannot be used.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {D τ : ℝ}

/-- `D_BM(Λ) ≥ D̄(Λ)` (p. 68), for sequences without finite accumulation points. -/
theorem classicalDensity_le_bmDensity (hΛ : ∀ r : ℝ, (Λ ∩ Icc (-r) r).Finite) :
    classicalDensity Λ ≤ bmDensity Λ := by
  sorry

/-- Finite sets have density zero. -/
theorem bmDensity_eq_zero_of_finite (hΛ : Λ.Finite) : bmDensity Λ = 0 := by
  sorry

/-- The lattice `ℤ / D` has density `D`. -/
theorem bmDensity_lattice (hD : 0 < D) :
    bmDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D := by
  sorry

/-- With the denominators `a_k²` of the printed definition Theorem 2.1 fails: a sequence that is not
a uniqueness set can have an arbitrarily large density, because of one point near the origin. -/
theorem bmDensityPosPrinted_counterexample (hτ : 0 < τ) (M : ℝ) :
    ∃ Λ : Set ℝ, Λ ⊆ Ioi 0 ∧ Λ.Infinite ∧ IsSeparatedReal Λ ∧ ¬ IsUniquenessPW τ Λ ∧
      ENNReal.ofReal M < bmDensityPosPrinted Λ := by
  sorry

end DHM

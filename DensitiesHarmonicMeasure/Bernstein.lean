/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Functions of exponential type bounded on the real line (M07)

Jensen's formula shows that such a function has at most the density of zeros of its type, and a
compactness argument gives the inequality `sup_ℝ |f| ≤ K sup_Λ |f|` for sequences `Λ` of larger
density.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {t D τ : ℝ} {f : ℂ → ℂ}

/-- A function of exponential type `π t`, bounded on `ℝ`, that vanishes on an injective sequence at
bounded distance from the lattice `ℤ / D`, `D > t`, is zero. -/
theorem eq_zero_of_forall_perturbed_lattice {L M : ℝ} (ht : 0 ≤ t) (htD : t < D)
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    {γ : ℤ → ℝ} (hinj : Function.Injective γ) (hγ : ∀ k, |γ k - k / D| ≤ L)
    (h0 : ∀ k, f (γ k) = 0) : f = 0 := by
  sorry

/-- Beurling's inequality: if `t < D⁻_BN(Λ)`, then `sup_ℝ |f| ≤ K sup_Λ |f|` for the functions of
exponential type `π t` bounded on `ℝ`. -/
theorem exists_norm_le_mul_of_lt_bnLowerDensity (ht : 0 ≤ t) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal t < bnLowerDensity Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|)) →
      ∀ m : ℝ, (∀ a ∈ Λ, ‖f a‖ ≤ m) → ∀ x : ℝ, ‖f x‖ ≤ K * m := by
  sorry

/-- A weak form of the first half of Theorem 2.1, from Jensen's formula: if
`liminf n_Λ(r)/(2r) > τ`, then `Λ` is a uniqueness set for `PW_τ`. -/
theorem isUniquenessPW_of_lt_liminf (hτ : 0 ≤ τ)
    (h : ENNReal.ofReal τ <
      liminf (fun r : ℝ ↦ ((Λ ∩ Icc (-r) r).encard : ℝ≥0∞) / ENNReal.ofReal (2 * r)) atTop) :
    IsUniquenessPW τ Λ := by
  sorry

end DHM

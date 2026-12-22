/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Lagrange functions of perturbed lattices (M05)

If `γ : ℤ → ℝ` is at bounded distance from the lattice `ℤ / D`, there are entire functions of
exponential type `π (D + ε)` that are `1` at `γ 0 = 0`, vanish at the other `γ k`, and decay like
`|x|⁻²`, with constants that do not depend on `γ`.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DHM

/-- The Lagrange function of a finite part of a perturbed lattice. The constant depends only on `D`,
`L`, `δ` and `ε`. -/
theorem exists_lagrange {D L δ ε : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℤ → ℝ, γ 0 = 0 → (∀ k, |γ k - k / D| ≤ L) → (∀ k, k ≠ 0 → δ ≤ |γ k|) →
      ∀ N : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧
        (∀ k : ℤ, k ≠ 0 → |k| ≤ N → g (γ k) = 0) ∧
        ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * (D + ε) * |z.im|) / (1 + ‖z‖) ^ 2 := by
  sorry

end DHM

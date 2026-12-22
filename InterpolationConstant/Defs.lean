/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

A. Nicolau, J. Ortega-Cerdà, K. Seip, *The constant of interpolation*, Pacific J. Math. **213**
(2004), 389–398 (MR2036925).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems. It is copied verbatim into `CIChallenge.lean`, so it must stay free of project
imports.

## Conventions

* The upper half-plane is the set `upperHalfPlaneSet = {z : ℂ | 0 < z.im}` of Mathlib. Functions on
  it are functions `ℂ → ℂ` or `ℂ → ℝ`, of which only the values on the half-plane matter.
* A finite or infinite sequence of distinct points is an injective family `Z : ι → ℂ` with values
  in the half-plane, indexed by a countable type `ι` (`CI.IsSequence`).
* The constant of interpolation and the three characteristics of the paper take values in `ℝ≥0∞`.
  There `a / 0 = ∞` for `a ≠ 0`, which is the right convention when a product `|B_j(z_j)|` is zero.
* The Blaschke product with one factor removed enters only through its modulus `|B_j(z)|`, the
  product of the pseudohyperbolic distances from `z` to the other points
  (`CI.blaschkeAt`). A product of numbers of `[0, 1]` always converges, possibly to `0`.
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*}

/-- A (finite or infinite) sequence of distinct points of the upper half-plane. -/
structure IsSequence (Z : ι → ℂ) : Prop where
  /-- The points are distinct. -/
  injective : Function.Injective Z
  /-- The points lie in the upper half-plane. -/
  im_pos : ∀ j, 0 < (Z j).im

/-- `Z` is an interpolating sequence: for each bounded sequence `w` of complex numbers the problem
`f (z_j) = w_j` has a bounded holomorphic solution `f` in the upper half-plane. -/
def IsInterpolating (Z : ι → ℂ) : Prop :=
  ∀ w : ι → ℂ, (∃ K : ℝ, ∀ j, ‖w j‖ ≤ K) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∃ C : ℝ, ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ C) ∧ ∀ j, f (Z j) = w j

/-- The constant of interpolation `M(Z)`: the smallest `C` such that every problem
`f (z_j) = w_j` with `|w_j| ≤ 1` has a holomorphic solution with `|f| ≤ C` in the upper
half-plane; `∞` if there is no such `C`. -/
def interpConst (Z : ι → ℂ) : ℝ≥0∞ :=
  sInf {C | ∀ w : ι → ℂ, (∀ j, ‖w j‖ ≤ 1) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
      (∀ z ∈ upperHalfPlaneSet, ‖f z‖ₑ ≤ C) ∧ ∀ j, f (Z j) = w j}

/-- The pseudohyperbolic distance `|(z - w) / (z - w̄)|` of the upper half-plane. -/
def pdist (z w : ℂ) : ℝ := ‖(z - w) / (z - conj w)‖

/-- The modulus `|B_j(z)| = ∏_{k ≠ j} |(z - z_k) / (z - z̄_k)|` of the Blaschke product of `Z` with
the factor of `z_j` removed. -/
def blaschkeAt (Z : ι → ℂ) (j : ι) (z : ℂ) : ℝ := ∏' k : {k // k ≠ j}, pdist z (Z k)

/-- Carleson's characteristic `δ(Z) = inf_j |B_j(z_j)|`. -/
def carlesonDelta (Z : ι → ℂ) : ℝ≥0∞ := ⨅ j, ENNReal.ofReal (blaschkeAt Z j (Z j))

/-- `u` is the least harmonic majorant of `|g|` in the upper half-plane. -/
structure IsLeastHarmonicMajorant (g : ℂ → ℂ) (u : ℂ → ℝ) : Prop where
  /-- `u` is harmonic. -/
  harmonic : HarmonicOnNhd u upperHalfPlaneSet
  /-- `u` majorizes `|g|`. -/
  norm_le : ∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ u z
  /-- `u` is below every harmonic majorant of `|g|`. -/
  le_of_harmonic : ∀ v : ℂ → ℝ, HarmonicOnNhd v upperHalfPlaneSet →
    (∀ z ∈ upperHalfPlaneSet, ‖g z‖ ≤ v z) → ∀ z ∈ upperHalfPlaneSet, u z ≤ v z

/-- The functions `g` allowed in the adjusted formula of P. Jones: `g` is holomorphic in the upper
half-plane, `g(i) = 1`, and `|g|` has a least harmonic majorant `u`. -/
structure IsAdmissible (g : ℂ → ℂ) (u : ℂ → ℝ) : Prop where
  /-- `g` is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ g upperHalfPlaneSet
  /-- The normalization `g(i) = 1`. -/
  map_I : g I = 1
  /-- `u` is the least harmonic majorant of `|g|`. -/
  isLeast : IsLeastHarmonicMajorant g u

/-- The affine map `z ↦ (z - x_j) / y_j` of the half-plane that sends `z_j = x_j + i y_j` to `i`. -/
def toI (a z : ℂ) : ℂ := (z - (a.re : ℂ)) / (a.im : ℂ)

/-- `c_J(Z, g) = sup_n U_n(z_n)`, where `U_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|` and
`u` is the least harmonic majorant of `|g|`. -/
def jonesConstOf (Z : ι → ℂ) (u : ℂ → ℝ) : ℝ≥0∞ :=
  ⨆ n, ∑' j : {j // (Z j).im ≤ (Z n).im},
    ENNReal.ofReal (u (toI (Z j) (Z n))) / ENNReal.ofReal (blaschkeAt Z j (Z j))

/-- `c_J(Z) = inf_g c_J(Z, g)`. -/
def jonesConst (Z : ι → ℂ) : ℝ≥0∞ :=
  ⨅ (g : ℂ → ℂ) (u : ℂ → ℝ) (_ : IsAdmissible g u), jonesConstOf Z u

/-- `c_HJ(Z) = sup_n ∑_{y_j ≤ y_n} 4 y_j (y_j + y_n) / |z_j - z̄_n|² · 1 / |B_j(z_j)|`, the
characteristic of the original formula of P. Jones. -/
def havinJonesConst (Z : ι → ℂ) : ℝ≥0∞ :=
  ⨆ n, ∑' j : {j // (Z j).im ≤ (Z n).im},
    ENNReal.ofReal (4 * (Z j).im * ((Z j).im + (Z n).im) / ‖Z j - conj (Z n)‖ ^ 2) /
      ENNReal.ofReal (blaschkeAt Z j (Z j))

/-- Havin's characteristic `c_H(Z) = sup_k ∑_j 4 y_k y_j / |z_k - z̄_j|² · 1 / |B_j(z_j)|`. -/
def havinConst (Z : ι → ℂ) : ℝ≥0∞ :=
  ⨆ k, ∑' j, ENNReal.ofReal (4 * (Z k).im * (Z j).im / ‖Z k - conj (Z j)‖ ^ 2) /
    ENNReal.ofReal (blaschkeAt Z j (Z j))

/-- The sequence `Z_γ = (i e^{k/γ})_{k ∈ ℤ}` of the extremal example. -/
def geomSeq (γ : ℝ) (k : ℤ) : ℂ := (Real.exp (k / γ) : ℂ) * I

end CI

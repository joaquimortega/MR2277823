/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Statement-level definitions

J. Ortega-Cerdà, K. Seip, *Harmonic measure and uniform densities*, Indiana Univ. Math. J. **53**
(2004), 905–923 (MR2086705).

This file imports only `Mathlib` and contains every definition that appears in the statements of
the main theorems. It is copied verbatim into `HMDChallenge.lean`, so it must stay free of project
imports.

## Conventions

* The unit disk is `𝔻 = ball 0 1`. A sequence of distinct points of the disk is a set `Λ ⊆ 𝔻`;
  separated sets are countable.
* Harmonic measure is defined as in the paper (p. 907): `ω_z` is the probability measure on `∂Ω`
  that represents the evaluation at `z` of the solution of the Dirichlet problem
  (`HMD.IsHarmonicMeasure`). The paper's `ω(z, A, Ω)` is `(harmonicMeasure Ω z).real A`.
* The densities take values in `ℝ≥0∞`. In the paper the denominator of `D⁺` is misprinted as
  `1 / (1 - r)`; it is `log (1 / (1 - r))`, as in `D⁻`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

/-! ## The disk and uniformly dense sequences -/

/-- The open unit disk `𝔻`. -/
abbrev 𝔻 : Set ℂ := ball (0 : ℂ) 1

/-- The pseudohyperbolic distance `ρ(z, w) = |(z - w) / (1 - w z̄)|`. -/
def rho (z w : ℂ) : ℝ :=
  ‖(z - w) / (1 - w * conj z)‖

/-- The closed pseudohyperbolic disk `D(z, r) = {w ∈ 𝔻 : ρ(z, w) ≤ r}`. -/
def pdisk (z : ℂ) (r : ℝ) : Set ℂ :=
  {w | w ∈ 𝔻 ∧ rho z w ≤ r}

/-- `Λ` is a separated sequence of points of the disk: `inf_{a ≠ b} ρ(a, b) > 0`. -/
structure IsSeparatedSeq (Λ : Set ℂ) : Prop where
  /-- The points lie in the disk. -/
  subset : Λ ⊆ 𝔻
  /-- The points are uniformly separated. -/
  separated : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ rho a b

/-- `Λ` is a uniformly dense sequence (p. 905): it is separated, and the disks `D(a, r)`, `a ∈ Λ`,
cover `𝔻` for some `r < 1`. -/
structure IsUniformlyDense (Λ : Set ℂ) : Prop extends IsSeparatedSeq Λ where
  /-- The disks `D(a, r)` cover the unit disk for some `r < 1`. -/
  covering : ∃ r : ℝ, r < 1 ∧ 𝔻 = ⋃ a ∈ Λ, pdisk a r

/-! ## Harmonic measure -/

/-- `Ω` is a Dirichlet domain: every continuous function on `∂Ω` extends to a function continuous
on the closure of `Ω` and harmonic in `Ω`. -/
def IsDirichletDomain (Ω : Set ℂ) : Prop :=
  ∀ g : ℂ → ℝ, ContinuousOn g (frontier Ω) →
    ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ EqOn u g (frontier Ω)

/-- `μ` is the harmonic measure of `Ω` at `z` (p. 907): a probability measure supported on `∂Ω`
such that `u(z) = ∫ u dμ` for every `u` continuous on the closure of `Ω` and harmonic in `Ω`. -/
structure IsHarmonicMeasure (Ω : Set ℂ) (z : ℂ) (μ : Measure ℂ) : Prop where
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- `μ` is supported on the boundary of `Ω`. -/
  measure_compl_frontier : μ (frontier Ω)ᶜ = 0
  /-- `μ` represents the evaluation at `z` of the solutions of the Dirichlet problem. -/
  integral_eq : ∀ u : ℂ → ℝ, HarmonicOnNhd u Ω → ContinuousOn u (closure Ω) → ∫ w, u w ∂μ = u z

open Classical in
/-- The harmonic measure `ω_z` of `Ω` at `z`. It exists and is unique on bounded Dirichlet domains
(`HMD.existsUnique_isHarmonicMeasure`); where there is none, the value is `0`. -/
def harmonicMeasure (Ω : Set ℂ) (z : ℂ) : Measure ℂ :=
  if h : ∃ μ, IsHarmonicMeasure Ω z μ then h.choose else 0

/-! ## Champagne subdomains -/

/-- The champagne subdomain `𝔻 \ ⋃_{a ∈ Λ} D(a, r_a)` of (1.1). -/
def champagne (Λ : Set ℂ) (r : ℂ → ℝ) : Set ℂ :=
  𝔻 \ ⋃ a ∈ Λ, pdisk a (r a)

/-- The domain `Ω(Λ, φ)` of Section 2, with bubbles of radii `r_a = φ(|a|)`. -/
def radialChampagne (Λ : Set ℂ) (φ : ℝ → ℝ) : Set ℂ :=
  champagne Λ fun a ↦ φ ‖a‖

/-- The hypotheses on `φ` in Section 2: nonincreasing on `(0, 1)`, positive, and bounded by a
constant less than `1`. (The bound is required in the introduction, p. 906; without it the integral
(2.1) may diverge at `0`, which has nothing to do with the exterior boundary.) -/
structure IsRadiusFunction (φ : ℝ → ℝ) : Prop where
  /-- `φ` is nonincreasing. -/
  antitoneOn : AntitoneOn φ (Ioo 0 1)
  /-- `φ` is positive. -/
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < φ t
  /-- `φ` is bounded by a constant less than `1`. -/
  bound : ∃ c : ℝ, c < 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, φ t ≤ c

/-- The finitely connected domain `Ω(Λ; z, r) = 𝔻 \ ⋃_{1/2 < ρ(a, z) < r} D(a, 1 - r)` of
Section 3. -/
def localChampagne (Λ : Set ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  champagne {a | a ∈ Λ ∧ 1 / 2 < rho a z ∧ rho a z < r} fun _ ↦ 1 - r

/-! ## Uniform densities -/

/-- The quotient `(∑_{ρ(a, z) < r} (1 - ρ(a, z))) / log (1 / (1 - r))` in the definition of the
uniform densities. -/
def densityQuotient (Λ : Set ℂ) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  (∑' a : {a | a ∈ Λ ∧ rho a z < r}, ENNReal.ofReal (1 - rho a z)) /
    ENNReal.ofReal (Real.log (1 / (1 - r)))

/-- The lower uniform density `D⁻(Λ)`. -/
def lowerDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z ∈ 𝔻, densityQuotient Λ z r) (𝓝[<] 1)

/-- The upper uniform density `D⁺(Λ)`. -/
def upperDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z ∈ 𝔻, densityQuotient Λ z r) (𝓝[<] 1)

/-- `log (1 / ω(z, ∂𝔻, Ω(Λ; z, r)))`, with values in `[0, ∞]`. For `r` close to `1`, uniformly in
`z`, the harmonic measure is positive (`HMD.eventually_harmonicMeasure_localChampagne_pos`). -/
def logInvHarmonicMeasure (Λ : Set ℂ) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  (ENNReal.log (harmonicMeasure (localChampagne Λ z r) z (sphere (0 : ℂ) 1))⁻¹).toENNReal

/-- The density `D_h⁻(Λ)` defined by harmonic measure (p. 912). -/
def lowerHarmonicDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ ⨅ z ∈ 𝔻, logInvHarmonicMeasure Λ z r) (𝓝[<] 1)

/-- The density `D_h⁺(Λ)` defined by harmonic measure (p. 912); here the centres are the points of
`Λ`. -/
def upperHarmonicDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ⨆ z ∈ Λ, logInvHarmonicMeasure Λ z r) (𝓝[<] 1)

/-! ## Analytic functions vanishing on `Λ` (Section 4) -/

/-- `f` is analytic in `𝔻` and `Z(f) = Λ`: the zeros of `f` in `𝔻` are the points of `Λ`, and they
are simple. -/
structure HasZeroSet (f : ℂ → ℂ) (Λ : Set ℂ) : Prop where
  /-- `f` is analytic in the disk. -/
  differentiableOn : DifferentiableOn ℂ f 𝔻
  /-- The zeros of `f` in the disk are the points of `Λ`. -/
  eq_zero_iff : ∀ z ∈ 𝔻, f z = 0 ↔ z ∈ Λ
  /-- The zeros are simple. -/
  deriv_ne_zero : ∀ z ∈ 𝔻, f z = 0 → deriv f z ≠ 0

/-- The pseudohyperbolic distance `ρ(z, Λ)` from `z` to `Λ`; it is `1` if `Λ = ∅`. -/
def rhoSet (z : ℂ) (Λ : Set ℂ) : ℝ :=
  sInf (insert 1 (rho z '' Λ))

/-- **Theorem A** of the paper (p. 912), quoted from K. Seip, *On Korenblum's density condition for
the zero sequences of `A^{-α}`*, J. Anal. Math. **67** (1995), for `Ψ` of class `C²`: if
`ΔΨ ≃ (1 - |z|²)⁻²` in `𝔻`, there is `g` analytic in `𝔻` with `Z(g)` uniformly dense and
`|g(z)| ≃ ρ(z, Z(g)) e^{Ψ(z)}`. It is a hypothesis of `HMD.lemma4_1` and `HMD.lemma4_2`, and it is
used nowhere else. -/
def TheoremA : Prop :=
  ∀ Ψ : ℂ → ℝ, ContDiffOn ℝ 2 Ψ 𝔻 →
    (∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c / (1 - ‖z‖ ^ 2) ^ 2 ≤ Laplacian.laplacian Ψ z ∧
      Laplacian.laplacian Ψ z ≤ C / (1 - ‖z‖ ^ 2) ^ 2) →
    ∃ (g : ℂ → ℂ) (S : Set ℂ), HasZeroSet g S ∧ IsUniformlyDense S ∧
      ∃ c C : ℝ, 0 < c ∧ ∀ z ∈ 𝔻, c * (rhoSet z S * Real.exp (Ψ z)) ≤ ‖g z‖ ∧
        ‖g z‖ ≤ C * (rhoSet z S * Real.exp (Ψ z))

end HMD

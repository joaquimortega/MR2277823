/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import HarmonicMeasureDensities.Champagne
public import InterpolationConstant.Duality
public import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# The theorem of Garnett, Gehring and Jones: Theorem 3.1 (M12)

Carleson's theorem is transported from the half-plane, and the harmonic measure condition is
compared with Carleson's condition by the maximum principle.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {c : ℝ}

/-- **Carleson's interpolation theorem** in the disk, with sums of Green functions: a separated `Λ`
is interpolating for `H^∞` if and only if the sums `∑_{a ≠ b} log 1/ρ(a, b)` are bounded. -/
theorem isInterpolatingHInf_iff_exists_sum_green_le (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔
      ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) → ∑ a ∈ F, HMD.green a b ≤ K := by
  sorry

/-- For a point `z` of the disk outside a bounded Dirichlet domain `Ω ⊆ 𝔻`, the harmonic measure of
the circle is `0`, by the conventions of the definition. -/
theorem harmonicMeasure_sphere_eq_zero_of_notMem {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ𝔻 : Ω ⊆ 𝔻)
    (hD : HMD.IsDirichletDomain Ω) {z : ℂ} (hz : z ∈ 𝔻) (hzΩ : z ∉ Ω) :
    (HMD.harmonicMeasure Ω z).real (sphere (0 : ℂ) 1) = 0 := by
  sorry

/-- Harnack's inequality for the Green function near a point `a`, with a constant that tends to `1`:
if `ρ(a, b) ≥ δ` and `ρ(a, z) = c < δ`, then `g(b, z) ≤ (δ + c)/(δ - c) g(b, a)`. -/
theorem green_le_mul_green {a b z : ℂ} {δ : ℝ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻)
    (hc : c < δ) (hab : δ ≤ HMD.rho a b) (haz : HMD.rho a z ≤ c) :
    HMD.green b z ≤ (δ + c) / (δ - c) * HMD.green b a := by
  sorry

/-- If the harmonic measures of `∂𝔻` in the domains `𝔻 \ ⋃_{a ≠ b} D(a, c)` at the points `b ∈ Λ`
are bounded below, then the sums of Green functions are bounded. -/
theorem exists_sum_green_le_of_harmonicMeasure (hΛ : HMD.IsSeparatedSeq Λ) (hc : c ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ b ∈ Λ, ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
      (sphere (0 : ℂ) 1)) :
    ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) →
      ∑ a ∈ F, HMD.green a b ≤ K := by
  sorry

/-- **Theorem 3.1** (Garnett, Gehring, Jones). A separated sequence `Λ` is interpolating for `H^∞`
if and only if `inf_{b ∈ Λ} ω(b, ∂𝔻, 𝔻 \ ⋃_{a ≠ b} D(a, c)) > 0` for some `0 < c < 1`. -/
theorem theorem3_1 (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔ ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Λ,
      ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
        (sphere (0 : ℂ) 1) := by
  sorry

end DHM

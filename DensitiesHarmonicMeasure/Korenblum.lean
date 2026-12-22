/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Bergman
public import DensitiesHarmonicMeasure.Entropy
public import HarmonicMeasureDensities.Disc

/-!
# Zeros of functions of the Bergman space: the first half of Theorem 2.5 (M11)

If `f ∈ B_τ` vanishes on `Λ` and is not zero, then `D_K(Λ) ≤ τ`. The proof is a sharp version of the
potential theoretic argument sketched in the paper. Harmonic measure is replaced by the maximum
principle in a domain a little larger than the flower of Korenblum, with explicit Poisson integrals
as majorants.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {τ : ℝ} {f : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ} {E : Finset ℂ}

/-! ## Poisson integrals -/

/-- The Poisson integral of a function on the unit circle. -/
def poissonInt (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * u ζ) 0 1

theorem poissonInt_zero (u : ℂ → ℝ) : poissonInt u 0 = Real.circleAverage u 0 1 := by
  sorry

/-- A Poisson integral is the real part of a holomorphic function. -/
theorem exists_re_eq_poissonInt (hu : CircleIntegrable u 0 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G 𝔻 ∧ ∀ z ∈ 𝔻, (G z).re = poissonInt u z := by
  have hu' : CircleIntegrable (fun ζ ↦ (u ζ : ℂ)) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu ⊢
    exact Complex.ofRealCLM.integrable_comp hu
  have hs : ∀ z ∈ ball (0 : ℂ) 1, z ∉ sphere (0 : ℂ) |1| := fun z hz h ↦ by
    rw [abs_one, mem_sphere_zero_iff_norm] at h
    exact (mem_ball_zero_iff.1 hz).ne h
  refine ⟨_, (differentiableOn_circleAverage_herglotzRieszKernel_smul hu').mono hs, fun z hz ↦ ?_⟩
  rw [re_circleAverage_herglotzRieszKernel_smul hu (hs z hz), poissonInt,
    ← poissonKernel_eq_re_herglotzRieszKernel]
  rfl

/-- If `u ≥ 0` and `u ≥ m` at almost all points of the circle at distance at most `2 (1 - |z|)`
from `z`, then the Poisson integral of `u` at `z` is at least `m / (4π)`. -/
theorem le_poissonInt (hu : CircleIntegrable u 0 1) (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ u ζ)
    (hz : z ∈ 𝔻) {m : ℝ}
    (h : ∀ᵐ θ : ℝ, ‖circleMap 0 1 θ - z‖ ≤ 2 * (1 - ‖z‖) → m ≤ u (circleMap 0 1 θ)) :
    m / (4 * Real.pi) ≤ poissonInt u z := by
  sorry

/-- `log 1/d(z, E)` is at most the Poisson integral of its boundary values. -/
theorem poissonInt_log_infDist_le (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) (hz : z ∈ 𝔻) :
    poissonInt (fun ζ ↦ Real.log (infDist ζ E)) z ≤ Real.log (infDist z E) := by
  sorry

/-! ## The majorants -/

/-- The growth of `f ∈ B_τ`, in mean: `log |f(z)| ≤ τ log 1/(1-|z|) + P[u](z)` with `u ≥ 0`
integrable on the circle. -/
theorem exists_log_norm_le (hf : MemBergman τ f) :
    ∃ u : ℂ → ℝ, CircleIntegrable u 0 1 ∧ (∀ ζ, 0 ≤ u ζ) ∧
      ∀ z ∈ 𝔻, f z ≠ 0 → Real.log ‖f z‖ ≤ τ * Real.log (1 / (1 - ‖z‖)) + poissonInt u z := by
  sorry

/-- The domain `{z ∈ 𝔻 : 1 - |z| > c (d(z, E) + η)^{1+ε}}`, which contains the flower of `E` up to
its points close to `E`. -/
def petal (E : Finset ℂ) (c η ε : ℝ) : Set ℂ :=
  {z | c * (infDist z E + η) ^ (1 + ε) < 1 - ‖z‖}

/-- The Green potentials of the points of the flower on the boundary of the larger domain: for `c`
small, `∑ log 1/ρ(z, a)` is at most the Poisson integral of a function of mean at most
`C c ∑ (1 - |a|)`. The constants depend only on `ε`. -/
theorem exists_sum_green_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ c ∈ Ioc 0 c₀, ∀ E : Finset ℂ, E.Nonempty →
      (E : Set ℂ) ⊆ sphere 0 1 → ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ flower E) →
      ∀ η : ℝ, 0 < η → (∀ a ∈ S, η ≤ 1 - ‖a‖) →
      (∀ a ∈ S, a ∈ petal E c η ε) ∧
      ∃ v : ℂ → ℝ, CircleIntegrable v 0 1 ∧
        Real.circleAverage v 0 1 ≤ C * c * ∑ a ∈ S, (1 - ‖a‖) ∧
        ∀ z ∈ frontier (petal E c η ε), ∑ a ∈ S, HMD.green a z ≤ poissonInt v z := by
  sorry

/-! ## The theorem -/

/-- The estimate behind Theorem 2.5: for `f ∈ B_τ` with `f(0) ≠ 0` and `τ' > τ`, the Blaschke sums
of finite sets of zeros in the flower of `E` are at most `τ' κ̂(E) + C`. -/
theorem exists_sum_log_le_entropy (hτ : 0 < τ) (hf : MemBergman τ f) (h0 : f 0 ≠ 0) {τ' : ℝ}
    (hτ' : τ < τ') :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ flower E ∧ f a = 0) →
        ∑ a ∈ S, Real.log (1 / ‖a‖) ≤ τ' * entropy E + C := by
  sorry

/-- If `f ∈ B_τ` vanishes on `Λ` and is not identically zero, then `D_K(Λ) ≤ τ`. -/
theorem korenblumDensity_le_of_memBergman (hτ : 0 < τ) (hf : MemBergman τ f)
    (hf0 : ¬ EqOn f 0 𝔻) (hΛ : ∀ a ∈ Λ, f a = 0) : korenblumDensity Λ ≤ ENNReal.ofReal τ := by
  sorry

/-- **Theorem 2.5**, first half (Korenblum, Seip): if `D_K(Λ) > τ`, then `Λ` is a uniqueness set for
`B_τ`. -/
theorem theorem2_5_uniqueness (hτ : 0 < τ) (h : ENNReal.ofReal τ < korenblumDensity Λ) :
    IsUniquenessBergman τ Λ := by
  sorry

end DHM

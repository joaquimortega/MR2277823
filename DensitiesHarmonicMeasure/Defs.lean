/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import HarmonicMeasureDensities.Defs

/-!
# Statement-level definitions

J. Ortega-Cerdà, *Densities and harmonic measure*, Potential Theory in Matsue, Adv. Stud. Pure Math.
**44** (2006), 67–76 (MR2277823).

This file imports only `Mathlib` and the definitions of the companion formalization of
J. Ortega-Cerdà, K. Seip, *Harmonic measure and uniform densities* (`HMD`, MR2086705), which has the
unit disk `𝔻`, the pseudohyperbolic distance `HMD.rho`, separated sequences, harmonic measure, the
densities of Seip and those defined by harmonic measure. Both files are copied verbatim into
`DHMChallenge.lean`.

## Conventions

* A sequence of distinct points is a set. Densities take values in `ℝ≥0∞`.
* Normalization of the Paley–Wiener space. The paper defines `PW_τ` by `|f(z)| ≤ C e^{τ |Im z|}`.
  With it the constants of Theorems 2.1–2.3 are wrong (`DHM.theorem2_1_printed_false`,
  `DHM.theorem2_2_printed_false`, `DHM.theorem2_3_printed_false`). Here, as in the corrected paper,
  `PW_τ` is defined by `|f(z)| ≤ C e^{π τ |Im z|}`, so that the critical density is `τ`. The space
  of the printed definition is `PW_{τ/π}`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

/-! ## The Paley–Wiener space (Sections 2.1 and 2.2) -/

/-- `f` belongs to the Paley–Wiener space `PW_τ`: it is entire, `|f(z)| ≤ C e^{π τ |Im z|}`, and
`f ∈ L²(ℝ)`. -/
structure MemPW (τ : ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is entire. -/
  differentiable : Differentiable ℂ f
  /-- `f` has exponential type at most `π τ`. -/
  exp_type : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (Real.pi * τ * |z.im|)
  /-- `f` is square integrable on the real line. -/
  memLp : MemLp (fun x : ℝ ↦ f x) 2 volume

/-- `Λ ⊆ ℝ` is a uniqueness set for `PW_τ`. -/
def IsUniquenessPW (τ : ℝ) (Λ : Set ℝ) : Prop :=
  ∀ f : ℂ → ℂ, MemPW τ f → (∀ a ∈ Λ, f a = 0) → f = 0

/-- `Λ ⊆ ℝ` is separated: `inf_{a ≠ b} |a - b| > 0`. -/
def IsSeparatedReal (Λ : Set ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|

/-- `Λ` is a sampling sequence for `PW_τ`, (2.1): `∑ |f(a)|² ≲ ∫ |f|² ≲ ∑ |f(a)|²`. -/
def IsSamplingPW (τ : ℝ) (Λ : Set ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ f : ℂ → ℂ, MemPW τ f →
    ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≤ C * ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ∧
    ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ C * ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2

/-- `Λ` is an interpolating sequence for `PW_τ`: the restriction `PW_τ → ℓ²(Λ)` is onto. -/
def IsInterpolatingPW (τ : ℝ) (Λ : Set ℝ) : Prop :=
  ∀ v : ℝ → ℂ, ∑' a : Λ, ‖v a‖ₑ ^ 2 < ∞ → ∃ f : ℂ → ℂ, MemPW τ f ∧ ∀ a ∈ Λ, f a = v a

/-! ## The Beurling–Malliavin density (Section 2.1) -/

/-- The classical upper density `limsup_{r → ∞} n_Λ(r) / (2 r)`, where `n_Λ(r)` is the number of
points of `Λ` in `[-r, r]`. (The paper prints `r → 0`.) -/
def classicalDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ ((Λ ∩ Icc (-r) r).encard : ℝ≥0∞) / ENNReal.ofReal (2 * r)) atTop

/-- The set `S_A(Λ)` of the `t > 0` such that `n_Λ(s) - n_Λ(t) > A (s - t)` for some `s > t`.
For `Λ ⊆ (0, ∞)` the difference `n_Λ(s) - n_Λ(t)` is the number of points of `Λ` in `(t, s]`. -/
def bmSet (A : ℝ) (Λ : Set ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ s : ℝ, t < s ∧ ENNReal.ofReal (A * (s - t)) < ((Λ ∩ Ioc t s).encard : ℝ≥0∞)}

/-- The size of an open set `S = ⋃ (a_k, b_k)`, `∑ (b_k - a_k)² / (1 + a_k)²`; the intervals are the
connected components of `S`. The paper prints the denominator `a_k²`; see `DHM.bmSizePrinted`. -/
def bmSize (S : Set ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
    (ediam (I : Set ℝ) / ENNReal.ofReal (1 + sInf (I : Set ℝ))) ^ 2

/-- The Beurling–Malliavin density of a sequence of positive numbers: the infimum of the `A > 0`
such that `S_A(Λ)` has finite size. -/
def bmDensityPos (Λ : Set ℝ) : ℝ≥0∞ :=
  ⨅ (A : ℝ) (_ : 0 < A) (_ : bmSize (bmSet A Λ) < ∞), ENNReal.ofReal A

/-- The Beurling–Malliavin density of a real sequence: the maximum of the densities of
`Λ ∩ (0, ∞)` and `-(Λ ∩ (-∞, 0))`. It is meant for sequences without finite accumulation
points, as in the paper: for `Λ = {1 - 1/n}` it is `0`, although `Λ` is a uniqueness set. -/
def bmDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  max (bmDensityPos (Λ ∩ Ioi 0)) (bmDensityPos ((fun x ↦ -x) '' (Λ ∩ Iio 0)))

/-- The size `∑ (b_k - a_k)² / a_k²` as printed. It is infinite if some `a_k = 0`, so that it
depends on finitely many points of the sequence. -/
def bmSizePrinted (S : Set ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
    (ediam (I : Set ℝ) / ENNReal.ofReal (sInf (I : Set ℝ))) ^ 2

/-- The density of a sequence of positive numbers defined with `DHM.bmSizePrinted`. -/
def bmDensityPosPrinted (Λ : Set ℝ) : ℝ≥0∞ :=
  ⨅ (A : ℝ) (_ : 0 < A) (_ : bmSizePrinted (bmSet A Λ) < ∞), ENNReal.ofReal A

/-! ## The Beurling–Nyquist densities (Section 2.2) -/

/-- The smallest number of points of `Λ` in an open interval of length `r`, divided by `r`. -/
def lowerCount (Λ : Set ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r

/-- The largest number of points of `Λ` in an open interval of length `r`, divided by `r`. -/
def upperCount (Λ : Set ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r

/-- The lower Beurling–Nyquist density. The lower limit is a limit (`DHM.tendsto_lowerCount`). -/
def bnLowerDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  liminf (lowerCount Λ) atTop

/-- The upper Beurling–Nyquist density. The upper limit is a limit (`DHM.tendsto_upperCount`). -/
def bnUpperDensity (Λ : Set ℝ) : ℝ≥0∞ :=
  limsup (upperCount Λ) atTop

/-! ## The Bergman space (Section 2.3) -/

/-- The square of the norm of the weighted Bergman space `B_τ`, `∫_𝔻 |f|² (1 - |z|)^{2τ-1}`. -/
def bergmanNormSq (τ : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in 𝔻, ‖f z‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ - 1))

/-- `f` belongs to the weighted Bergman space `B_τ`. -/
structure MemBergman (τ : ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is holomorphic in the disk. -/
  differentiableOn : DifferentiableOn ℂ f 𝔻
  /-- The norm of `f` is finite. -/
  norm_lt_top : bergmanNormSq τ f < ∞

/-- `Λ` is an interpolating sequence for `B_τ`. -/
def IsInterpolatingBergman (τ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ v : ℂ → ℂ, ∑' a : Λ, ‖v a‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖(a : ℂ)‖) ^ (2 * τ + 1)) < ∞ →
    ∃ f : ℂ → ℂ, MemBergman τ f ∧ ∀ a ∈ Λ, f a = v a

/-- `Λ` is a uniqueness set for `B_τ`. -/
def IsUniquenessBergman (τ : ℝ) (Λ : Set ℂ) : Prop :=
  ∀ f : ℂ → ℂ, MemBergman τ f → (∀ a ∈ Λ, f a = 0) → EqOn f 0 𝔻

/-! ## The Korenblum density (Section 2.4) -/

/-- The length of the arc of `𝕋 \ E` that starts at the point `e` of the finite set `E ⊆ 𝕋` and
goes counterclockwise to the next point of `E`; it is `2π` if `E = {e}`. -/
def arcLength (E : Finset ℂ) (e : ℂ) : ℝ :=
  sInf {θ : ℝ | 0 < θ ∧ θ ≤ 2 * Real.pi ∧ e * exp (θ * I) ∈ E}

/-- The Beurling–Carleson entropy `κ̂(E) = ∑_k |I_k|/2π (log (2π/|I_k|) + 1)`, where the `I_k` are
the arcs complementary to `E`. (The paper prints `log (2/π) |I_k|`; see `DHM.entropyPrinted`.) -/
def entropy (E : Finset ℂ) : ℝ :=
  ∑ e ∈ E, arcLength E e / (2 * Real.pi) * (Real.log (2 * Real.pi / arcLength E e) + 1)

/-- The entropy as printed, `∑_k |I_k|/2π (log (2/π) |I_k| + 1)`, read as
`∑_k |I_k|/2π (log ((2/π) |I_k|) + 1)`. -/
def entropyPrinted (E : Finset ℂ) : ℝ :=
  ∑ e ∈ E, arcLength E e / (2 * Real.pi) * (Real.log (2 / Real.pi * arcLength E e) + 1)

/-- The Korenblum flower `F(E) = {z ∈ 𝔻 : d(z/|z|, E) ≤ 1 - |z|}`. -/
def flower (E : Finset ℂ) : Set ℂ :=
  {z | z ∈ 𝔻 ∧ infDist (z / ‖z‖) E ≤ 1 - ‖z‖}

/-- The Blaschke sum `σ(Λ, E) = ∑ log 1/|a|` over the points of `Λ` in the flower `F(E)`. A point at
the origin does not count (`log (1/0) = 0` in Lean). -/
def blaschkeSum (Λ : Set ℂ) (E : Finset ℂ) : ℝ≥0∞ :=
  ∑' a : (Λ ∩ flower E : Set ℂ), ENNReal.ofReal (Real.log (1 / ‖(a : ℂ)‖))

/-- The infimum of the `A > 0` such that `σ(Λ, E) - A κ(E)` is bounded above for `E ⊆ 𝕋` finite and
not empty, for a given entropy `κ`. -/
def densityOfEntropy (κ : Finset ℂ → ℝ) (Λ : Set ℂ) : ℝ≥0∞ :=
  ⨅ (A : ℝ) (_ : 0 < A) (_ : ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
    blaschkeSum Λ E ≠ ∞ ∧ (blaschkeSum Λ E).toReal - A * κ E ≤ C), ENNReal.ofReal A

/-- The Korenblum density `D_K(Λ)`. -/
def korenblumDensity (Λ : Set ℂ) : ℝ≥0∞ :=
  densityOfEntropy entropy Λ

/-! ## Interpolation by bounded functions (Section 3) -/

/-- `Λ` is an interpolating sequence for `H^∞`: every bounded function on `Λ` is the restriction of
a bounded holomorphic function in the disk. -/
def IsInterpolatingHInf (Λ : Set ℂ) : Prop :=
  ∀ v : ℂ → ℂ, (∃ K : ℝ, ∀ a ∈ Λ, ‖v a‖ ≤ K) →
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 ∧ (∃ C : ℝ, ∀ z ∈ 𝔻, ‖f z‖ ≤ C) ∧ ∀ a ∈ Λ, f a = v a

end DHM

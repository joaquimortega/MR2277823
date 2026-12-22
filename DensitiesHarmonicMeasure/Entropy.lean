/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs

/-!
# The Beurling–Carleson entropy (M10)

The entropy `κ̂(E)` is, up to a bounded term, the mean of `log 1/d(ζ, E)` on the circle. With the
entropy printed in the paper the Korenblum density of every sequence is infinite.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology

namespace DHM

variable {E : Finset ℂ} {e : ℂ}

theorem arcLength_mem (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) :
    0 < arcLength E e ∧ arcLength E e ≤ 2 * π := by
  sorry

/-- The arcs that start at the points of `E` cover the circle. -/
theorem exists_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ e ∈ E, ∃ θ : ℝ, 0 ≤ θ ∧ θ < arcLength E e ∧ ζ = e * exp (θ * I) := by
  sorry

/-- On the arc that starts at `e` the distance to `E` is at least `2/π` times the distance, along
the arc, to its nearest endpoint. -/
theorem le_infDist_of_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ arcLength E e) :
    2 / π * min θ (arcLength E e - θ) ≤ infDist (e * exp (θ * I)) E := by
  sorry

theorem entropy_nonneg (hE : (E : Set ℂ) ⊆ sphere 0 1) : 0 ≤ entropy E := by
  sorry

theorem circleIntegrable_log_infDist (E : Finset ℂ) :
    CircleIntegrable (fun ζ ↦ Real.log (infDist ζ E)) 0 1 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp [CircleIntegrable]
  have hi : ∀ e : ℂ, CircleIntegrable (fun ζ ↦ Real.log ‖ζ - e‖) 0 1 := fun e ↦
    MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ z - e) (by fun_prop)
  have hsum : CircleIntegrable (fun ζ ↦ Real.log 2 + ∑ e ∈ E, |Real.log ‖ζ - e‖|) 0 1 := by
    have h := (circleIntegrable_const (Real.log 2) (0 : ℂ) 1).add
      (CircleIntegrable.sum E fun e _ ↦ (hi e).abs)
    refine h.congr ?_
    exact fun θ _ ↦ by simp
  refine IntervalIntegrable.mono_fun hsum ?_ (Eventually.of_forall fun θ ↦ ?_)
  · exact (Real.measurable_log.comp
      ((continuous_infDist_pt _).comp (continuous_circleMap 0 1)).measurable).aestronglyMeasurable
  · obtain ⟨e, he, hd⟩ := E.finite_toSet.isCompact.exists_infDist_eq_dist hne (circleMap 0 1 θ)
    simp only [hd, dist_eq_norm, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have h1 := Finset.single_le_sum (f := fun e ↦ |Real.log ‖circleMap 0 1 θ - e‖|)
      (fun _ _ ↦ abs_nonneg _) he
    have h3 := Real.log_nonneg one_le_two
    linarith

/-- The mean of `log 1/d(ζ, E)` on the circle is at most `κ̂(E) + C`. -/
theorem exists_neg_circleAverage_log_infDist_le :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      -circleAverage (fun ζ ↦ Real.log (infDist ζ E)) 0 1 ≤ entropy E + C := by
  sorry

/-- The printed entropy of the `N`-th roots of unity is `log (4/N) + 1`. -/
theorem exists_entropyPrinted_eq {N : ℕ} (hN : 0 < N) :
    ∃ E : Finset ℂ, E.Nonempty ∧ (E : Set ℂ) ⊆ sphere 0 1 ∧
      entropyPrinted E = Real.log (4 / N) + 1 := by
  sorry

/-- With the printed entropy the density of every sequence, even of the empty one, is infinite; so
Theorem 2.5 fails. -/
theorem densityOfEntropy_entropyPrinted (Λ : Set ℂ) : densityOfEntropy entropyPrinted Λ = ∞ := by
  sorry

end DHM

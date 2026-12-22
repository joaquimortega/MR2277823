/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Meromorphic.Divisor
public import TauCeti.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two inequalities for holomorphic functions

The mean value bound for `|f|²` on a disc, used in the Paley–Wiener space (M01) and in the Bergman
space (M09), and Jensen's formula as an inequality for a finite set of zeros (M07 and M09).
-/

@[expose] public noncomputable section

open Complex Set MeasureTheory Metric
open scoped ENNReal

namespace DHM

/-- The square of the extended norm as an `ENNReal.ofReal`. -/
theorem enorm_sq_eq_ofReal {E : Type*} [SeminormedAddGroup E] (w : E) :
    ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The mean value bound on a disc: `|f(z)|² ≤ (π δ²)⁻¹ ∫_{D(z, δ)} |f|²`. -/
theorem enorm_sq_le_setLIntegral_ball {f : ℂ → ℂ} {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (closedBall z δ)) :
    ‖f z‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.pi * δ ^ 2)⁻¹ * ∫⁻ w in ball z δ, ‖f w‖ₑ ^ 2 := by
  have hint : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z δ) :=
    ((hf.continuousOn.norm.pow 2).integrableOn_compact
      (isCompact_closedBall z δ)).mono_set ball_subset_closedBall
  have h := hf.norm_rpow_le_setAverage_ball hδ zero_le_two
  simp only [Real.rpow_two] at h
  rw [setAverage_eq, Complex.volume_real_ball z hδ.le, smul_eq_mul] at h
  rw [enorm_sq_eq_ofReal, setLIntegral_enorm_sq_eq_ofReal_setIntegral hint,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- Jensen's formula, as an inequality for a finite set `Z` of zeros in the disc `|z| ≤ r`:
`∑_{u ∈ Z} log (r / |u|) + log |f(0)|` is at most the mean of `log |f|` on the circle `|z| = r`. -/
theorem sum_log_add_le_circleAverage {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (h0 : f 0 ≠ 0) (Z : Finset ℂ)
    (hZ : ∀ u ∈ Z, f u = 0 ∧ ‖u‖ ≤ r) :
    ∑ u ∈ Z, Real.log (r / ‖u‖) + Real.log ‖f 0‖ ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r := by
  rw [← abs_of_pos hr] at hf
  rw [hf.circleAverage_log_norm h0]
  simp only [zero_sub, norm_neg, ← div_eq_mul_inv]
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) |r|)
  have hlog : ∀ u : ℂ, ‖u‖ ≤ r → 0 ≤ Real.log (r / ‖u‖) := fun u hu ↦ by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · simp [← h]
    · exact Real.log_nonneg ((one_le_div h).2 hu)
  have hterm : ∀ u, 0 ≤ (D u : ℝ) * Real.log (r / ‖u‖) := fun u ↦ by
    by_cases hu : u ∈ closedBall (0 : ℂ) |r|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u) (hlog u ?_)
      rwa [mem_closedBall_zero_iff, abs_of_pos hr] at hu
    · simp [D, hu]
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hsupp : (Function.support fun u ↦ (D u : ℝ) * Real.log (r / ‖u‖)) ⊆ hfin.toFinset :=
    fun u hu ↦ hfin.mem_toFinset.2 fun h ↦ hu (by simp [h])
  have hD : ∀ u ∈ Z, 1 ≤ D u := fun u hu ↦
    hf.one_le_divisor_of_eq_zero (convex_closedBall _ _).isPreconnected
      ⟨0, mem_closedBall_self (abs_nonneg r), h0⟩
      (by rw [mem_closedBall_zero_iff, abs_of_pos hr]; exact (hZ u hu).2) (hZ u hu).1
  have hsub : Z ⊆ hfin.toFinset := fun u hu ↦
    hfin.mem_toFinset.2 fun h ↦ absurd (h ▸ hD u hu) (by norm_num)
  gcongr
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hterm u)
  exact le_mul_of_one_le_left (hlog u (hZ u hu).2) (mod_cast hD u hu)

end DHM

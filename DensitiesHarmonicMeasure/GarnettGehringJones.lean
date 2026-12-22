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

open Complex Set Filter MeasureTheory Metric InnerProductSpace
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

/-- For a point `z` of the disk outside a Dirichlet domain `Ω ⊆ 𝔻`, the harmonic measure of
the circle is `0`, by the conventions of the definition. -/
theorem harmonicMeasure_sphere_eq_zero_of_notMem {Ω : Set ℂ} (hΩ𝔻 : Ω ⊆ 𝔻)
    (hD : HMD.IsDirichletDomain Ω) {z : ℂ} (hz : z ∈ 𝔻) (hzΩ : z ∉ Ω) :
    (HMD.harmonicMeasure Ω z).real (sphere (0 : ℂ) 1) = 0 := by
  classical
  by_cases h : ∃ μ, HMD.IsHarmonicMeasure Ω z μ
  swap
  · simp [HMD.harmonicMeasure, h]
  have hμ : HMD.IsHarmonicMeasure Ω z (HMD.harmonicMeasure Ω z) := by
    rw [HMD.harmonicMeasure, dite_eq_left h]; exact h.choose_spec
  set μ := HMD.harmonicMeasure Ω z
  have := hμ.isProbabilityMeasure
  have hfr : ∀ᵐ w ∂μ, w ∈ frontier Ω := hμ.measure_compl_frontier
  by_cases hzc : z ∈ closure Ω
  · obtain ⟨v, hv, hvc, hvf⟩ := hD (fun w ↦ ‖w - z‖) (by fun_prop)
    have hzf : z ∈ frontier Ω := ⟨hzc, fun h ↦ hzΩ (interior_subset h)⟩
    have h0 : ∫ w, v w ∂μ = 0 := by
      rw [hμ.integral_eq v hv hvc, hvf hzf]; simp
    have hae : v =ᵐ[μ] fun w ↦ ‖w - z‖ := hfr.mono fun w hw ↦ hvf hw
    rw [integral_congr_ae hae] at h0
    have hint : Integrable (fun w ↦ ‖w - z‖) μ := by
      refine Integrable.of_bound (by fun_prop) 2 (hfr.mono fun w hw ↦ ?_)
      have h1 : w ∈ closedBall (0 : ℂ) 1 :=
        closure_minimal (hΩ𝔻.trans ball_subset_closedBall) isClosed_closedBall hw.1
      have h2 := mem_closedBall_zero_iff.1 h1
      have h3 := mem_ball_zero_iff.1 hz
      rw [norm_norm]
      linarith [norm_sub_le w z]
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint] at h0
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun w hw ↦ ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, norm_eq_zero, sub_eq_zero]
    rintro rfl
    rw [mem_sphere_zero_iff_norm] at hw
    exact (mem_ball_zero_iff.1 hz).ne hw
  · exfalso
    have key := hμ.integral_eq (fun w ↦ if w = z then 1 else 0) (fun w hw ↦ by
        have hwz : w ≠ z := fun h ↦ hzΩ (h ▸ hw)
        refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ (0 : ℝ)) ?_).2 (harmonicAt_const _)
        filter_upwards [isOpen_ne.mem_nhds hwz] with x hx using ite_eq_right hx)
      ((continuousOn_const (c := (0 : ℝ))).congr fun w hw ↦ by
        rw [ite_eq_right]; rintro rfl; exact hzc hw)
    have : ∫ w, (if w = z then (1 : ℝ) else 0) ∂μ = 0 :=
      integral_eq_zero_of_ae (hfr.mono fun w hw ↦ by
        change (if w = z then (1 : ℝ) else 0) = 0
        rw [ite_eq_right]; rintro rfl; exact hzc hw.1)
    rw [this] at key
    simp at key

/-- Harnack's inequality for the Green function near a point `a`, with a constant that tends to `1`:
if `ρ(a, b) ≥ δ` and `ρ(a, z) ≤ c < δ`, then `g(b, z) ≤ (δ + c)/(δ - c) g(b, a)`. -/
theorem green_le_mul_green {a b z : ℂ} {δ : ℝ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻)
    (hc : c < δ) (hab : δ ≤ HMD.rho a b) (haz : HMD.rho a z ≤ c) :
    HMD.green b z ≤ (δ + c) / (δ - c) * HMD.green b a := by
  have hδ1 : δ < 1 := hab.trans_lt (HMD.rho_lt_one ha hb)
  have hsub : ball (0 : ℂ) δ ⊆ 𝔻 := ball_subset_ball hδ1.le
  have hbm := HMD.mob_mem ha hb
  have hh : HarmonicOnNhd (HMD.green (HMD.mob a b)) (ball (0 : ℂ) δ) := fun w hw ↦
    HMD.harmonicOnNhd_green hbm w ⟨hsub hw, fun h ↦ by
      rw [mem_singleton_iff] at h
      rw [mem_ball_zero_iff, h, HMD.norm_mob] at hw
      exact absurd hw (not_lt.2 hab)⟩
  have hw : HMD.mob a z ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, HMD.norm_mob]; linarith
  have := (hh.harnack_inequality_center
    (fun w hw ↦ HMD.green_nonneg hbm (ball_subset_closedBall (hsub hw))) hw).2
  rw [sub_zero, HMD.norm_mob, HMD.green_mob_mob ha hb hz, ← HMD.mob_self a,
    HMD.green_mob_mob ha hb ha] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_
    (HMD.green_nonneg hb (ball_subset_closedBall ha)))
  have := HMD.rho_nonneg a z
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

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

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Bergman
public import DensitiesHarmonicMeasure.Entropy
public import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Zeros of functions of the Bergman space: the first half of Theorem 2.5 (M11)

If `f ∈ B_τ` vanishes on `Λ` and is not zero, then `D_K(Λ) ≤ τ`. The proof is a sharp version of the
potential theoretic argument sketched in the paper. Harmonic measure is replaced by the maximum
principle in a domain a little larger than the flower of Korenblum, with explicit Poisson integrals
as majorants.

## Implementation notes

* The domain `petal E c η ε` replaces the flower. The Green function of the disk is compared with
  the majorants at its frontier, so neither harmonic measure nor the Green function of the domain
  is used.
* The zeros are divided out with the factors `z - a`, and the factors `1 - ā z` are put back; on the
  frontier this gives the sum of the Green functions of the disk.
* NOTEBOOK: the sketch in the paper uses `g(0, y, F(E)) ≥ c (1 - |y|)`, which fails for `y` near the
  boundary of `F(E)` and near its corners.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {τ : ℝ} {f : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ} {E : Finset ℂ}

/-! ## Distances in the disk -/

/-- The point of the circle with the argument of `z` is the closest to `z`. -/
private theorem norm_circleMap_arg_sub (hz : ‖z‖ ≤ 1) : ‖circleMap 0 1 (arg z) - z‖ = 1 - ‖z‖ := by
  have h : circleMap 0 1 (arg z) - z = ((1 - ‖z‖ : ℝ) : ℂ) * exp (arg z * I) := by
    rw [circleMap_zero, ofReal_one, one_mul, ofReal_sub, ofReal_one, sub_mul, one_mul,
      norm_mul_exp_arg_mul_I]
  rw [h, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (sub_nonneg.2 hz)]

/-- `z ↦ d(z, E)` is a Lipschitz function. -/
private theorem infDist_le_add_norm_sub (E : Finset ℂ) (z ζ : ℂ) :
    infDist z E ≤ infDist ζ E + ‖z - ζ‖ := by
  rw [← dist_eq_norm]
  exact infDist_le_infDist_add_dist

/-- On the unit circle `|1 - ā ζ| = |ζ - a|`. -/
private theorem norm_one_sub_conj_mul_of_norm_eq_one (a : ℂ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖1 - conj a * ζ‖ = ‖ζ - a‖ := by
  rw [Complex.norm_one_sub_conj_mul_comm, Complex.norm_one_sub_conj_mul hζ, norm_sub_rev]

/-! ## Poisson integrals -/

/-- The Poisson kernel on the unit circle. -/
private theorem poissonKernel_circleMap (z : ℂ) (θ : ℝ) :
    poissonKernel 0 z (circleMap 0 1 θ) = (1 - ‖z‖ ^ 2) / ‖circleMap 0 1 θ - z‖ ^ 2 := by
  simp [poissonKernel_def]

/-- The Poisson kernel is nonnegative. -/
private theorem poissonKernel_circleMap_nonneg (hz : z ∈ 𝔻) (θ : ℝ) :
    0 ≤ poissonKernel 0 z (circleMap 0 1 θ) := by
  rw [poissonKernel_circleMap]
  exact div_nonneg (by nlinarith [norm_nonneg z, mem_ball_zero_iff.1 hz]) (sq_nonneg _)

/-- The Poisson integral of a function on the unit circle. -/
def poissonInt (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * u ζ) 0 1

/-- The Poisson integral at the origin is the mean. -/
theorem poissonInt_zero (u : ℂ → ℝ) : poissonInt u 0 = Real.circleAverage u 0 1 := by
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hζ
  simp [poissonKernel_def, hζ]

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

/-- The integrand of a Poisson integral is integrable. -/
private theorem circleIntegrable_poissonKernel_mul (hu : CircleIntegrable u 0 1) (hz : z ∈ 𝔻) :
    CircleIntegrable (fun ζ ↦ poissonKernel 0 z ζ * u ζ) 0 1 := by
  have hs : z ∉ sphere (0 : ℂ) |1| := fun h ↦ by
    rw [abs_one, mem_sphere_zero_iff_norm] at h
    exact (mem_ball_zero_iff.1 hz).ne h
  have hc : ContinuousOn (fun θ ↦ poissonKernel 0 z (circleMap 0 1 θ)) (uIcc 0 (2 * Real.pi)) :=
    (continuousOn_poissonKernel_sphere hs).comp (continuous_circleMap 0 1).continuousOn
      fun θ _ ↦ circleMap_mem_sphere' 0 1 θ
  exact IntervalIntegrable.continuousOn_mul hu hc

/-- Poisson integrals are additive. -/
private theorem poissonInt_sum {ι : Type*} {s : Finset ι} {v : ι → ℂ → ℝ}
    (hv : ∀ i ∈ s, CircleIntegrable (v i) 0 1) (hz : z ∈ 𝔻) :
    poissonInt (fun ζ ↦ ∑ i ∈ s, v i ζ) z = ∑ i ∈ s, poissonInt (v i) z := by
  simp only [poissonInt, Finset.mul_sum]
  exact Real.circleAverage_fun_sum fun i hi ↦ circleIntegrable_poissonKernel_mul (hv i hi) hz

/-- The Poisson integral of a sum of two functions. -/
private theorem poissonInt_add {v : ℂ → ℝ} (hu : CircleIntegrable u 0 1)
    (hv : CircleIntegrable v 0 1) (hz : z ∈ 𝔻) :
    poissonInt (fun ζ ↦ u ζ + v ζ) z = poissonInt u z + poissonInt v z := by
  simp only [poissonInt, mul_add]
  exact Real.circleAverage_fun_add (circleIntegrable_poissonKernel_mul hu hz)
    (circleIntegrable_poissonKernel_mul hv hz)

/-- Poisson integrals commute with scalars. -/
private theorem poissonInt_const_mul (c : ℝ) (u : ℂ → ℝ) (z : ℂ) :
    poissonInt (fun ζ ↦ c * u ζ) z = c * poissonInt u z := by
  simp only [poissonInt, mul_left_comm _ c]
  exact Real.circleAverage_fun_smul (a := c) (f := fun ζ ↦ poissonKernel 0 z ζ * u ζ)

/-- If `u ≥ 0` and `u ≥ m` at almost all points of the circle at distance at most `2 (1 - |z|)`
from `z`, then the Poisson integral of `u` at `z` is at least `m / (4π)`. -/
theorem le_poissonInt (hu : CircleIntegrable u 0 1) (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ u ζ)
    (hz : z ∈ 𝔻) {m : ℝ}
    (h : ∀ᵐ θ : ℝ, ‖circleMap 0 1 θ - z‖ ≤ 2 * (1 - ‖z‖) → m ≤ u (circleMap 0 1 θ)) :
    m / (4 * Real.pi) ≤ poissonInt u z := by
  set δ := 1 - ‖z‖ with hδ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hδ0 : 0 < δ := sub_pos.2 hz1
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith [norm_nonneg z]
  set α := arg z
  set F : ℝ → ℝ := fun θ ↦ poissonKernel 0 z (circleMap 0 1 θ) * u (circleMap 0 1 θ) with hF
  have hper : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    simp only [hF, periodic_circleMap 0 1 θ]
  have hFint : ∀ a b : ℝ, IntervalIntegrable F volume a b := fun a b ↦
    hper.intervalIntegrable₀ Real.two_pi_pos.ne' (circleIntegrable_poissonKernel_mul hu hz) a b
  have hnorm : ∀ θ, ‖circleMap 0 1 θ‖ = 1 := fun θ ↦ by simp
  have hF0 : ∀ θ, 0 ≤ F θ := by
    intro θ
    exact mul_nonneg (poissonKernel_circleMap_nonneg hz θ)
      (h0 _ (mem_sphere_zero_iff_norm.2 (hnorm θ)))
  have hclose : ∀ θ ∈ Icc (α - δ) (α + δ), ‖circleMap 0 1 θ - z‖ ≤ 2 * δ := by
    intro θ hθ
    have h1 : ‖circleMap 0 1 θ - circleMap 0 1 α‖ ≤ δ := by
      have h2 := (lipschitzWith_circleMap 0 1).dist_le_mul θ α
      rw [dist_eq_norm, Real.dist_eq, map_one, NNReal.coe_one, one_mul] at h2
      exact h2.trans (abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    have h3 : ‖circleMap 0 1 α - z‖ = δ := norm_circleMap_arg_sub hz1.le
    have := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 1 θ) (circleMap 0 1 α) z
    linarith
  have hlow : ∀ᵐ θ : ℝ, θ ∈ Icc (α - δ) (α + δ) → m / (4 * δ) ≤ F θ := by
    filter_upwards [h] with θ hθ hθm
    have h1 := hclose θ hθm
    rcases le_total m 0 with hm | hm
    · exact (div_nonpos_of_nonpos_of_nonneg hm (by positivity)).trans (hF0 θ)
    have hpos : 0 < ‖circleMap 0 1 θ - z‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun he ↦ ?_)
      rw [← he, hnorm] at hz1
      exact lt_irrefl _ hz1
    have hP : 1 / (4 * δ) ≤ poissonKernel 0 z (circleMap 0 1 θ) := by
      rw [poissonKernel_circleMap,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : ‖circleMap 0 1 θ - z‖ ^ 2 ≤ (2 * δ) ^ 2 := by gcongr
      have h3 : δ ≤ 1 - ‖z‖ ^ 2 := by rw [hδ]; nlinarith [norm_nonneg z]
      nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * δ by positivity)]
    calc m / (4 * δ) = 1 / (4 * δ) * m := by ring
      _ ≤ F θ := mul_le_mul hP (hθ h1) hm ((by positivity : (0:ℝ) ≤ 1 / (4 * δ)).trans hP)
  have hmono : ∫ _ in (α - δ)..(α + δ), m / (4 * δ) ≤ ∫ θ in (α - δ)..(α + δ), F θ := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) intervalIntegrable_const
      (hFint _ _) ?_
    exact (ae_restrict_iff' measurableSet_Icc).2 hlow
  have hbig : ∫ θ in (α - δ)..(α + δ), F θ ≤ ∫ θ in (α - Real.pi)..(α + Real.pi), F θ :=
    intervalIntegral.integral_mono_interval (by linarith [Real.pi_gt_three]) (by linarith)
      (by linarith [Real.pi_gt_three]) (Eventually.of_forall hF0) (hFint _ _)
  have hshift : ∫ θ in (0 : ℝ)..2 * Real.pi, F θ = ∫ θ in (α - Real.pi)..(α + Real.pi), F θ := by
    have := hper.intervalIntegral_add_eq 0 (α - Real.pi)
    rwa [zero_add, show α - Real.pi + 2 * Real.pi = α + Real.pi by ring] at this
  have hval : ∫ _ in (α - δ)..(α + δ), m / (4 * δ) = m / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  rw [poissonInt, Real.circleAverage_def, smul_eq_mul, show m / (4 * Real.pi) =
    (2 * Real.pi)⁻¹ * (m / 2) by field_simp; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  change m / 2 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, F θ
  rw [hshift, ← hval]
  exact hmono.trans hbig

/-- `log 1/d(z, E)` is at most the Poisson integral of its boundary values. -/
theorem poissonInt_log_infDist_le (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) (hz : z ∈ 𝔻) :
    poissonInt (fun ζ ↦ Real.log (infDist ζ E)) z ≤ Real.log (infDist z E) := by
  obtain ⟨e, he, hd⟩ := E.finite_toSet.isCompact.exists_infDist_eq_dist hne z
  have hlog : CircleIntegrable (fun ζ ↦ Real.log ‖ζ - e‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ z - e) (by fun_prop)
  have h1 := circleAverage_poissonKernel_smul_log₀ (hE he) hz
  rw [hd, dist_eq_norm, ← h1, poissonInt]
  refine intervalIntegral.integral_mono_ae Real.two_pi_pos.le
    (circleIntegrable_poissonKernel_mul (circleIntegrable_log_infDist E) hz)
    (circleIntegrable_poissonKernel_mul hlog hz) |> fun h ↦ ?_
  rw [Real.circleAverage_def, Real.circleAverage_def]
  refine smul_le_smul_of_nonneg_left (h ?_) (by positivity)
  have hcount := E.finite_toSet.countable.preimage_circleMap 0 one_ne_zero
  filter_upwards [hcount.ae_notMem volume] with θ hθ
  have hpos : 0 < infDist (circleMap 0 1 θ) E :=
    (E.finite_toSet.isClosed.notMem_iff_infDist_pos hne).1 hθ
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_)
    (poissonKernel_circleMap_nonneg hz θ)
  rw [← dist_eq_norm]
  exact infDist_le_dist_of_mem he

/-! ## The majorants -/

/-- The arc of the circle seen from `w` under the aperture `5` has length at most `50π(1-|w|)`. -/
private theorem volume_setOf_norm_circleMap_sub_le {w : ℂ} (hw : w ∈ 𝔻) :
    volume.restrict (Ioc 0 (2 * Real.pi)) {θ | ‖circleMap 0 1 θ - w‖ ≤ 5 * (1 - ‖w‖)} ≤
      ENNReal.ofReal (50 * Real.pi * (1 - ‖w‖)) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  set s := 1 - ‖w‖ with hs
  have hs0 : 0 < s := sub_pos.2 hw1
  have hq : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  set K := 25 * s ^ 2 / (1 - ‖w‖ ^ 2) with hK
  set P : ℝ → ℝ := fun θ ↦ poissonKernel 0 w (circleMap 0 1 θ) with hP
  have hPval : ∀ θ, P θ = (1 - ‖w‖ ^ 2) / ‖circleMap 0 1 θ - w‖ ^ 2 := poissonKernel_circleMap w
  have hP0 : ∀ θ, 0 ≤ P θ := poissonKernel_circleMap_nonneg hw
  have h1 : CircleIntegrable (fun _ ↦ (1 : ℝ)) 0 1 := circleIntegrable_const _ _ _
  have hPint : IntervalIntegrable P volume 0 (2 * Real.pi) := by
    have := circleIntegrable_poissonKernel_mul h1 hw
    simpa only [mul_one, CircleIntegrable] using this
  have hmean : ∫ θ in (0 : ℝ)..2 * Real.pi, P θ = 2 * Real.pi := by
    have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul (c := 0) (R := 1)
      (w := w) (f := fun _ : ℂ ↦ (1 : ℝ)) (fun x _ ↦ InnerProductSpace.harmonicAt_const _) hw
    rw [Real.circleAverage_def, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne',
      mul_one] at h
    simpa [hP] using h
  have hm : Measurable fun θ ↦ ‖circleMap 0 1 θ - w‖ :=
    ((continuous_circleMap 0 1).sub continuous_const).norm.measurable
  set T := {θ | ‖circleMap 0 1 θ - w‖ ≤ 5 * s}
  have hTm : MeasurableSet T := measurableSet_le hm measurable_const
  have hle : ∀ θ, T.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ ≤ ENNReal.ofReal (K * P θ) := by
    intro θ
    by_cases hθ : θ ∈ T
    swap
    · simp [indicator_of_notMem hθ]
    rw [indicator_of_mem hθ, ENNReal.one_le_ofReal]
    have hd : s ≤ ‖circleMap 0 1 θ - w‖ := by
      have := norm_sub_norm_le (circleMap 0 1 θ) w
      rwa [norm_circleMap_zero, abs_one] at this
    have hd0 : 0 < ‖circleMap 0 1 θ - w‖ := hs0.trans_le hd
    have h2 : K * P θ = 25 * s ^ 2 / ‖circleMap 0 1 θ - w‖ ^ 2 := by
      rw [hPval, hK]
      field_simp
    rw [h2, one_le_div (by positivity)]
    have h3 : ‖circleMap 0 1 θ - w‖ ^ 2 ≤ (5 * s) ^ 2 := by gcongr; exact hθ
    linarith
  have hKP : IntegrableOn (fun θ ↦ K * P θ) (Ioc 0 (2 * Real.pi)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hPint).const_mul K
  calc volume.restrict (Ioc 0 (2 * Real.pi)) T
      = ∫⁻ θ in Ioc 0 (2 * Real.pi), T.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ :=
        (lintegral_indicator_one hTm).symm
    _ ≤ ∫⁻ θ in Ioc 0 (2 * Real.pi), ENNReal.ofReal (K * P θ) := lintegral_mono hle
    _ = ENNReal.ofReal (∫ θ in Ioc 0 (2 * Real.pi), K * P θ) := by
        refine (ofReal_integral_eq_lintegral_ofReal hKP (Eventually.of_forall fun θ ↦ ?_)).symm
        exact mul_nonneg (div_nonneg (by positivity) hq.le) (hP0 θ)
    _ ≤ ENNReal.ofReal (50 * Real.pi * s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le, hmean, hK,
          div_mul_eq_mul_div, div_le_iff₀ hq]
        have h4 : s ≤ 1 - ‖w‖ ^ 2 := by rw [hs]; nlinarith [norm_nonneg w]
        nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 50 * Real.pi * s by positivity)]

/-- A property of a `2π`-periodic function which holds a.e. on `(0, 2π]` holds a.e. -/
private theorem ae_of_periodic {p : ℝ → Prop} (hp : Function.Periodic p (2 * Real.pi))
    (h : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), p θ) : ∀ᵐ θ : ℝ, p θ := by
  rw [ae_restrict_iff' measurableSet_Ioc] at h
  have h' : ∀ᵐ θ : ℝ, ∀ n : ℤ, θ + n • (2 * Real.pi) ∈ Ioc 0 (2 * Real.pi) →
      p (θ + n • (2 * Real.pi)) :=
    ae_all_iff.2 fun n ↦
      (measurePreserving_add_right volume (n • (2 * Real.pi))).quasiMeasurePreserving.ae h
  filter_upwards [h'] with θ hθ
  have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 θ
  rw [zero_add, toIocMod, sub_eq_add_neg, ← neg_zsmul] at h1
  have h2 := hθ _ h1
  rwa [hp.zsmul _ θ] at h2

/-- The density `|f(w)|² (1 - |w|)^{2τ-2}` in the disk, zero outside. -/
private def growthDensity (τ : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℝ≥0∞ :=
  ‖𝔻.indicator f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 2))

/-- The set of the `(θ, w)` such that `w` is in a cone with vertex `e^{iθ}`. -/
private def coneSet : Set (ℝ × ℂ) := {p | ‖circleMap 0 1 p.1 - p.2‖ ≤ 5 * (1 - ‖p.2‖)}

/-- The integral of `|f(w)|² (1 - |w|)^{2τ-2}` over a cone with vertex `e^{iθ}`. -/
private def coneInt (τ : ℝ) (f : ℂ → ℂ) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in 𝔻, coneSet.indicator (fun p ↦ growthDensity τ f p.2) (θ, w)

/-- The integrand of `coneInt` is measurable. -/
private theorem measurable_coneInt_integrand (hf : DifferentiableOn ℂ f 𝔻) :
    Measurable (coneSet.indicator fun p : ℝ × ℂ ↦ growthDensity τ f p.2) := by
  classical
  have hg : Measurable (𝔻.indicator f) := by
    have := hf.continuousOn.measurable_piecewise
      (g := fun _ ↦ (0 : ℂ)) continuousOn_const measurableSet_ball
    exact this
  have hk : Measurable (growthDensity τ f) := (hg.eNorm.pow_const 2).mul
    ((measurable_const.sub measurable_norm).pow_const _).ennreal_ofReal
  exact (hk.comp measurable_snd).indicator
    (measurableSet_le (Continuous.measurable (by fun_prop)) (by fun_prop))

/-- `coneInt` is a periodic function of the angle. -/
private theorem periodic_coneInt : Function.Periodic (coneInt τ f) (2 * Real.pi) := fun θ ↦ by
  refine lintegral_congr fun w ↦ indicator_eq_indicator ?_ rfl
  simp only [coneSet, mem_ofPred_eq, periodic_circleMap 0 1 θ]

/-- The density of the Bergman norm in terms of `growthDensity`. -/
private theorem growthDensity_mul {w : ℂ} (hw : w ∈ 𝔻) :
    growthDensity τ f w * ENNReal.ofReal (1 - ‖w‖) =
      ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 1)) := by
  have h0 : 0 < 1 - ‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw)
  rw [growthDensity, indicator_of_mem hw, mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), ← Real.rpow_add_one h0.ne']
  ring_nf

/-- The integral of `coneInt` over the circle is controlled by the Bergman norm (Tonelli). -/
private theorem setLIntegral_coneInt_le (hf : DifferentiableOn ℂ f 𝔻) :
    ∫⁻ θ in Ioc 0 (2 * Real.pi), coneInt τ f θ ≤
      ENNReal.ofReal (50 * Real.pi) * bergmanNormSq τ f := by
  unfold coneInt
  rw [lintegral_lintegral_swap
      (f := fun θ w ↦ coneSet.indicator (fun p ↦ growthDensity τ f p.2) (θ, w))
      (measurable_coneInt_integrand hf).aemeasurable, bergmanNormSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
  have h1 : (fun θ ↦ coneSet.indicator (fun p ↦ growthDensity τ f p.2) (θ, w)) =
      {θ | ‖circleMap 0 1 θ - w‖ ≤ 5 * (1 - ‖w‖)}.indicator fun _ ↦ growthDensity τ f w :=
    funext fun _ ↦ indicator_eq_indicator Iff.rfl rfl
  have hm : MeasurableSet {θ | ‖circleMap 0 1 θ - w‖ ≤ 5 * (1 - ‖w‖)} :=
    measurableSet_le ((continuous_circleMap 0 1).sub continuous_const).norm.measurable
      measurable_const
  rw [h1, lintegral_indicator_const hm, ← growthDensity_mul hw]
  refine (mul_le_mul_right (volume_setOf_norm_circleMap_sub_le hw) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 50 * Real.pi)]
  ring

/-- The mean value bound in terms of `coneInt`, at the angles near `z`. -/
private theorem exists_sq_norm_mul_le_coneInt (τ : ℝ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f 𝔻 → ∀ z ∈ 𝔻, ∀ θ : ℝ,
      coneInt τ f θ < ∞ → ‖circleMap 0 1 θ - z‖ ≤ 2 * (1 - ‖z‖) →
        ‖f z‖ ^ 2 * (1 - ‖z‖) ^ (2 * τ) ≤ C₁ * (coneInt τ f θ).toReal := by
  obtain ⟨C₀, -, hC₀⟩ := exists_enorm_sq_le_setLIntegral τ
  refine ⟨3 / 2 * C₀, by positivity, fun f hf z hz θ hθ hclose ↦ ?_⟩
  set δ := 1 - ‖z‖
  have hδ0 : 0 < δ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hball : ∫⁻ w in ball z (δ / 2), ‖f w‖ₑ ^ 2 * ENNReal.ofReal ((1 - ‖w‖) ^ (2 * τ - 1)) ≤
      ENNReal.ofReal (3 / 2 * δ) * coneInt τ f θ := by
    have hsub : ball z (δ / 2) ⊆ 𝔻 := fun w hw ↦ by
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' w z]
    refine le_trans ?_ (mul_le_mul_right (lintegral_mono_set hsub) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
    have hw𝔻 := hsub hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := norm_le_norm_add_norm_sub' w z
    have h2 := norm_le_norm_add_norm_sub' z w
    rw [norm_sub_rev z w] at h2
    have hmem : (θ, w) ∈ coneSet := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub (circleMap 0 1 θ) z w
      rw [norm_sub_rev z w] at h3
      change ‖circleMap 0 1 θ - w‖ ≤ 5 * (1 - ‖w‖)
      linarith
    rw [← growthDensity_mul hw𝔻, indicator_of_mem hmem]
    rw [mul_comm]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have hmain := (hC₀ f hf z hz).trans (mul_le_mul_right hball _)
  have hreal : ‖f z‖ ^ 2 * δ ^ (2 * τ + 1) ≤ C₀ * (3 / 2 * δ * (coneInt τ f θ).toReal) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hθ.ne)) hmain
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      toReal_eNorm, ENNReal.toReal_ofReal (Real.rpow_nonneg hδ0.le _),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 / 2 * δ), ENNReal.coe_toReal] at h1
  rw [Real.rpow_add_one hδ0.ne'] at hreal
  refine le_of_mul_le_mul_right ?_ hδ0
  linear_combination hreal

/-- The growth of `f ∈ B_τ`, in mean: `log |f(z)| ≤ τ log 1/(1-|z|) + P[u](z)` with `u ≥ 0`
integrable on the circle. -/
theorem exists_log_norm_le (hf : MemBergman τ f) :
    ∃ u : ℂ → ℝ, CircleIntegrable u 0 1 ∧ (∀ ζ, 0 ≤ u ζ) ∧
      ∀ z ∈ 𝔻, f z ≠ 0 → Real.log ‖f z‖ ≤ τ * Real.log (1 / (1 - ‖z‖)) + poissonInt u z := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_sq_norm_mul_le_coneInt τ
  set A : ℝ → ℝ≥0∞ := coneInt τ f
  have hAm : Measurable A :=
    (measurable_coneInt_integrand hf.differentiableOn).lintegral_prod_right'
  have hAper : Function.Periodic A (2 * Real.pi) := periodic_coneInt
  have hAfin : ∫⁻ θ in Ioc 0 (2 * Real.pi), A θ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.norm_lt_top.ne)
      (setLIntegral_coneInt_le hf.differentiableOn)
  set U : ℝ → ℝ := fun θ ↦ 2 * Real.pi * Real.log (1 + C₁ * (A θ).toReal) with hU
  set u : ℂ → ℝ := fun ζ ↦ U (arg ζ) with hu
  have huU : ∀ θ, u (circleMap 0 1 θ) = U θ := by
    intro θ
    obtain ⟨n, h3⟩ := exists_eq_add_zsmul_two_pi (a := arg (circleMap 0 1 θ)) (b := θ) (by
      rw [exp_arg_mul_I (by simp), circleMap_zero, ofReal_one, one_mul])
    have h4 : A (arg (circleMap 0 1 θ)) = A θ := by rw [h3]; exact hAper.zsmul n θ
    simp only [hu, hU, h4]
  have h1U : ∀ θ, 1 ≤ 1 + C₁ * (A θ).toReal := fun θ ↦
    le_add_of_nonneg_right (mul_nonneg hC₁0 ENNReal.toReal_nonneg)
  have hU0 : ∀ θ, 0 ≤ U θ := fun θ ↦ mul_nonneg Real.two_pi_pos.le (Real.log_nonneg (h1U θ))
  have hUm : Measurable U :=
    measurable_const.mul (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul hAm.ennreal_toReal)))
  have huint : CircleIntegrable u 0 1 := by
    have h1 : IntegrableOn (fun θ ↦ 2 * Real.pi * (C₁ * (A θ).toReal))
        (Ioc 0 (2 * Real.pi)) :=
      ((integrable_toReal_of_lintegral_ne_top hAm.aemeasurable hAfin).const_mul C₁).const_mul _
    have h2 : IntegrableOn U (Ioc 0 (2 * Real.pi)) := by
      refine h1.mono' hUm.aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (hU0 θ)]
      refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
      have := Real.log_le_sub_one_of_pos (one_pos.trans_le (h1U θ))
      linarith
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    simpa only [huU] using h2
  have hu0 : ∀ ζ, 0 ≤ u ζ := fun ζ ↦ hU0 _
  refine ⟨u, huint, hu0, fun z hz hfz ↦ ?_⟩
  set δ := 1 - ‖z‖
  have hδ0 : 0 < δ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hfin : ∀ᵐ θ : ℝ, A θ < ∞ :=
    ae_of_periodic (fun θ ↦ by simp only [hAper θ]) (ae_lt_top hAm hAfin)
  have key : 4 * Real.pi * (Real.log ‖f z‖ + τ * Real.log δ) / (4 * Real.pi) ≤
      poissonInt u z := by
    refine le_poissonInt huint (fun ζ _ ↦ hu0 ζ) hz ?_
    filter_upwards [hfin] with θ hθ hclose
    rw [huU]
    have hreal' : ‖f z‖ ^ 2 * δ ^ (2 * τ) ≤ 1 + C₁ * (A θ).toReal := by
      linarith [hC₁ f hf.differentiableOn z hz θ hθ hclose]
    have hfz0 : 0 < ‖f z‖ := norm_pos_iff.2 hfz
    have hlog := Real.log_le_log (mul_pos (pow_pos hfz0 2) (Real.rpow_pos_of_pos hδ0 _)) hreal'
    rw [Real.log_mul (pow_pos hfz0 2).ne' (Real.rpow_pos_of_pos hδ0 _).ne', Real.log_pow,
      Real.log_rpow hδ0] at hlog
    push_cast at hlog
    have := mul_le_mul_of_nonneg_left hlog Real.two_pi_pos.le
    simp only [hU]
    linear_combination this
  rw [mul_div_cancel_left₀ _ (by positivity : 4 * Real.pi ≠ 0)] at key
  rw [one_div, Real.log_inv]
  linarith

/-- The domain `{z ∈ 𝔻 : 1 - |z| > c (d(z, E) + η)^{1+ε}}`, which contains the flower of `E` up to
its points close to `E`. -/
def petal (E : Finset ℂ) (c η ε : ℝ) : Set ℂ :=
  {z | c * (infDist z E + η) ^ (1 + ε) < 1 - ‖z‖}

/-- The function which defines the boundary of `petal` is continuous. -/
private theorem continuous_boundary (E : Finset ℂ) (c η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun z : ℂ ↦ c * (infDist z E + η) ^ (1 + ε) := by
  have h1 : Continuous fun z : ℂ ↦ infDist z E + η :=
    (continuous_infDist_pt (E : Set ℂ)).add continuous_const
  exact continuous_const.mul (h1.rpow_const fun _ ↦ Or.inr (by linarith))

/-- The set `petal` is open. -/
private theorem isOpen_petal (E : Finset ℂ) (c η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (petal E c η ε) :=
  isOpen_lt (continuous_boundary E c η hε) (continuous_const.sub continuous_norm)

/-- The equation of the frontier of `petal`. -/
private theorem one_sub_norm_eq_of_mem_frontier_petal {c η ε : ℝ} (hε : 0 < ε)
    (hz : z ∈ frontier (petal E c η ε)) : 1 - ‖z‖ = c * (infDist z E + η) ^ (1 + ε) := by
  rw [(isOpen_petal E c η hε).frontier_eq] at hz
  exact le_antisymm (not_lt.1 hz.2) (closure_lt_subset_le (continuous_boundary E c η hε)
    (continuous_const.sub continuous_norm) hz.1)

/-- `petal` is contained in a smaller disk. -/
private theorem petal_subset_closedBall {c η ε : ℝ} (hc : 0 ≤ c) (hη : 0 ≤ η) (hε : 0 < ε) :
    petal E c η ε ⊆ closedBall 0 (1 - c * η ^ (1 + ε)) := fun z hz ↦ by
  have h1 : c * η ^ (1 + ε) ≤ c * (infDist z E + η) ^ (1 + ε) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hη
      (le_add_of_nonneg_left infDist_nonneg) (by linarith)) hc
  have h2 : c * (infDist z E + η) ^ (1 + ε) < 1 - ‖z‖ := hz
  rw [mem_closedBall_zero_iff]
  linarith

/-- The origin belongs to `petal`. -/
private theorem zero_mem_petal {c η ε : ℝ} (hc : c ≤ 1 / 8) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hne : E.Nonempty) (hE : (E : Set ℂ) ⊆ sphere 0 1) :
    (0 : ℂ) ∈ petal E c η ε := by
  have hd0 : infDist (0 : ℂ) E ≤ 1 := by
    obtain ⟨e, he⟩ := hne
    refine (infDist_le_dist_of_mem (Finset.mem_coe.2 he)).trans_eq ?_
    rw [dist_zero_left, mem_sphere_zero_iff_norm.1 (hE he)]
  change c * (infDist (0 : ℂ) E + η) ^ (1 + ε) < 1 - ‖(0 : ℂ)‖
  have h1 : (infDist (0 : ℂ) E + η) ^ (1 + ε) ≤ 2 ^ (2 : ℝ) :=
    (Real.rpow_le_rpow (add_nonneg infDist_nonneg hη.le) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  rw [Real.rpow_two] at h1
  have h2 := mul_le_mul hc h1
    (Real.rpow_nonneg (add_nonneg infDist_nonneg hη.le) _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [norm_zero]
  linarith

/-- The mean of `|ζ - b|^{ε-1}` on the circle does not depend on the point `b` of the circle. -/
private theorem exists_circleAverage_rpow_sub_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ I₀ : ℝ, 0 ≤ I₀ ∧ ∀ b ∈ sphere (0 : ℂ) 1,
      CircleIntegrable (fun ζ ↦ ‖ζ - b‖ ^ (ε - 1)) 0 1 ∧
        Real.circleAverage (fun ζ ↦ ‖ζ - b‖ ^ (ε - 1)) 0 1 = I₀ := by
  set k : ℝ → ℝ := fun θ ↦ ‖circleMap 0 1 θ - 1‖ ^ (ε - 1) with hk
  have hper : Function.Periodic k (2 * Real.pi) := fun θ ↦ by
    simp only [hk, periodic_circleMap 0 1 θ]
  have hkm : Measurable k :=
    ((continuous_circleMap 0 1).sub continuous_const).norm.measurable.pow_const _
  have hk0 : ∀ θ, 0 ≤ k θ := fun θ ↦ Real.rpow_nonneg (norm_nonneg _) _
  -- integrability near the singularity
  have hpos : IntervalIntegrable k volume 0 Real.pi := by
    have h1 : IntervalIntegrable (fun θ : ℝ ↦ (2 / Real.pi) ^ (ε - 1) * θ ^ (ε - 1))
        volume 0 Real.pi :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine h1.mono_fun' hkm.aestronglyMeasurable ?_
    rw [uIoc_of_le Real.pi_pos.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ ↦ ?_)
    change ‖k θ‖ ≤ (2 / Real.pi) ^ (ε - 1) * θ ^ (ε - 1)
    rw [Real.norm_of_nonneg (hk0 θ)]
    have hθ0 := hθ.1
    have h2 : 2 / Real.pi * θ ≤ ‖circleMap 0 1 θ - 1‖ := by
      have h3 : ‖circleMap 0 1 θ - 1‖ = 2 * |Real.sin (θ / 2)| := by
        rw [circleMap_zero, ofReal_one, one_mul, mul_comm, norm_exp_I_mul_ofReal_sub_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      have h4 := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith [hθ.2])
      have := le_abs_self (Real.sin (θ / 2))
      rw [h3]
      linarith
    have h5 : (0 : ℝ) < 2 / Real.pi * θ := mul_pos (div_pos two_pos Real.pi_pos) hθ0
    rw [← Real.mul_rpow (div_pos two_pos Real.pi_pos).le hθ0.le]
    exact Real.rpow_le_rpow_of_nonpos h5 h2 (by linarith)
  have hsymm : ∀ θ, k (-θ) = k θ := by
    intro θ
    have h1 : circleMap 0 1 (-θ) - 1 = conj (circleMap 0 1 θ - 1) := by
      rw [map_sub, map_one, circleMap_zero, circleMap_zero, map_mul, conj_ofReal,
        ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, neg_mul, mul_neg]
    simp only [hk, h1, RCLike.norm_conj]
  have hfull : IntervalIntegrable k volume (-Real.pi) Real.pi := by
    have h1 : IntervalIntegrable k volume (-Real.pi) 0 := by
      have := ((IntervalIntegrable.iff_comp_neg (by simp)).1 hpos).symm
      simpa only [hsymm, neg_zero] using this
    exact h1.trans hpos
  have hall : ∀ a b : ℝ, IntervalIntegrable k volume a b := fun a b ↦ by
    refine hper.intervalIntegrable Real.two_pi_pos.ne' (t := -Real.pi) ?_ a b
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  refine ⟨(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, k θ, ?_, fun b hb ↦ ?_⟩
  · exact mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ ↦ hk0 θ)
  have hrot : ∀ θ, ‖circleMap 0 1 θ - b‖ ^ (ε - 1) = k (θ - arg b) := by
    intro θ
    have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.1 hb
    have h2 := norm_mul_exp_arg_mul_I b
    rw [hb1, ofReal_one, one_mul] at h2
    have h3 : circleMap 0 1 θ - b = exp (arg b * I) * (circleMap 0 1 (θ - arg b) - 1) := by
      rw [mul_sub, mul_one, circleMap_zero, circleMap_zero, ofReal_one, one_mul, one_mul,
        ← Complex.exp_add, h2]
      congr 2
      push_cast
      ring
    simp only [hk, h3, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hint : CircleIntegrable (fun ζ ↦ ‖ζ - b‖ ^ (ε - 1)) 0 1 := by
    have h1 := (hall (-arg b) (2 * Real.pi - arg b)).comp_sub_right (arg b)
    rw [neg_add_cancel, sub_add_cancel] at h1
    simpa only [CircleIntegrable, hrot] using h1
  refine ⟨hint, ?_⟩
  rw [Real.circleAverage_def, smul_eq_mul]
  simp only [hrot]
  rw [intervalIntegral.integral_comp_sub_right k (arg b), zero_sub]
  have h1 := hper.intervalIntegral_add_eq (-arg b) 0
  rw [zero_add, neg_add_eq_sub] at h1
  rw [h1]

/-- A point of the flower of `E` is in the disk, at distance at most `2 (1 - |a|)` from `E`. -/
private theorem norm_lt_one_and_infDist_le_of_mem_flower {a : ℂ} (ha : a ∈ flower E) :
    ‖a‖ < 1 ∧ infDist a E ≤ 2 * (1 - ‖a‖) := by
  obtain ⟨ha1, ha2⟩ := ha
  have ha1' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha1
  refine ⟨ha1', ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [norm_zero, ofReal_zero, div_zero, sub_zero] at ha2 ⊢
    linarith
  have h1 : a / ‖a‖ = circleMap 0 1 (arg a) := by
    rw [circleMap_zero, ofReal_one, one_mul,
      div_eq_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 ha0)), mul_comm, norm_mul_exp_arg_mul_I]
  have h2 := norm_circleMap_arg_sub ha1'.le
  rw [← h1, norm_sub_rev] at h2
  have := infDist_le_add_norm_sub E a (a / ‖a‖)
  linarith

/-- `x^{1+ε} ≤ 3x` for `0 ≤ x ≤ 3` and `0 < ε ≤ 1`. -/
private theorem rpow_one_add_le {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 ≤ x) (hx3 : x ≤ 3) :
    x ^ (1 + ε) ≤ 3 * x := by
  rcases hx.eq_or_lt with rfl | hx0
  · rw [Real.zero_rpow (by linarith), mul_zero]
  rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hx
  calc x ^ ε ≤ 3 ^ ε := Real.rpow_le_rpow hx hx3 hε.le
    _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε1
    _ = 3 := Real.rpow_one 3

/-- The majorant of the Green function with pole `a`, on the unit circle. -/
private def majorant (E : Finset ℂ) (c η ε : ℝ) (a ζ : ℂ) : ℝ :=
  1152 * Real.pi * c * (infDist ζ E + η) ^ (1 + ε) * (1 - ‖a‖) / ‖1 - conj a * ζ‖ ^ 2

/-- The majorant is integrable on the circle. -/
private theorem circleIntegrable_majorant {c η ε : ℝ} (hε : 0 < ε) {a : ℂ} (ha : ‖a‖ < 1) :
    CircleIntegrable (majorant E c η ε a) 0 1 := by
  refine ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.div ?_ (by fun_prop)
    fun ζ hζ ↦ ?_)
  · refine ((continuous_const.mul ?_).mul continuous_const).continuousOn
    exact ((continuous_infDist_pt _).add continuous_const).rpow_const
      fun _ ↦ Or.inr (by linarith)
  · rw [mem_sphere_zero_iff_norm] at hζ
    rw [norm_one_sub_conj_mul_of_norm_eq_one a hζ]
    have h1 := norm_sub_norm_le ζ a
    exact pow_ne_zero _ (by linarith)

/-- The mean of the majorant is at most a constant times `c (1 - |a|)`. -/
private theorem circleAverage_majorant_le {c η ε I₀ : ℝ} (hc0 : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hI : ∀ b ∈ sphere (0 : ℂ) 1,
      CircleIntegrable (fun ζ ↦ ‖ζ - b‖ ^ (ε - 1)) 0 1 ∧
        Real.circleAverage (fun ζ ↦ ‖ζ - b‖ ^ (ε - 1)) 0 1 = I₀)
    {a : ℂ} (ha1 : ‖a‖ < 1) (hda : infDist a E ≤ 2 * (1 - ‖a‖)) (hη : 0 < η)
    (htη : η ≤ 1 - ‖a‖) :
    Real.circleAverage (majorant E c η ε a) 0 1 ≤
      32 * (1152 * Real.pi) * c * (1 - ‖a‖) * I₀ := by
  have hvint : CircleIntegrable (majorant E c η ε a) 0 1 := circleIntegrable_majorant hε ha1
  set C₂ : ℝ := 1152 * Real.pi with hC₂
  set t := 1 - ‖a‖ with ht
  have ht0 : 0 < t := sub_pos.2 ha1
  set d : ℂ → ℝ := fun z ↦ infDist z E with hd
  set b : ℂ := circleMap 0 1 (arg a)
  have hb1 : b ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one _
  have hab : ‖a - b‖ = t := by rw [norm_sub_rev, norm_circleMap_arg_sub ha1.le]
  obtain ⟨hbint, hbavg⟩ := hI b hb1
  set K : ℝ := 32 * C₂ * c * t with hK
  have : 0 ≤ K := by positivity
  have hKint : CircleIntegrable (fun ζ ↦ K * ‖ζ - b‖ ^ (ε - 1)) 0 1 := by
    simpa only [CircleIntegrable] using IntervalIntegrable.const_mul hbint K
  have hmono : Real.circleAverage (majorant E c η ε a) 0 1 ≤
      Real.circleAverage (fun ζ ↦ K * ‖ζ - b‖ ^ (ε - 1)) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    refine smul_le_smul_of_nonneg_left (intervalIntegral.integral_mono_ae
      Real.two_pi_pos.le hvint hKint ?_) (by positivity)
    have hcount := (countable_singleton b).preimage_circleMap 0 one_ne_zero
    filter_upwards [hcount.ae_notMem volume] with θ hθ
    set ζ := circleMap 0 1 θ with hζdef
    have hζ : ‖ζ‖ = 1 := by simp [hζdef]
    have hζb : 0 < ‖ζ - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hθ)
    set r := ‖ζ - a‖ with hr
    have htr : t ≤ r := by
      have := norm_sub_norm_le ζ a
      linarith
    have hr0 : 0 < r := ht0.trans_le htr
    have hdζ : d ζ + η ≤ 4 * r := by
      have h1 := infDist_le_add_norm_sub E ζ a
      simp only [hd]
      linarith
    have hζb2 : ‖ζ - b‖ ≤ 2 * r := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub ζ a b
      linarith
    have h1 : (d ζ + η) ^ (1 + ε) ≤ 16 * r ^ (1 + ε) := by
      refine (Real.rpow_le_rpow (add_nonneg infDist_nonneg hη.le) hdζ (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num) hr0.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr0.le _)
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        (by linarith : 1 + ε ≤ 2)).trans_eq ?_
      norm_num
    have h2 : r ^ (ε - 1) ≤ 2 * ‖ζ - b‖ ^ (ε - 1) := by
      have h3 := Real.rpow_le_rpow_of_nonpos hζb hζb2 (by linarith : ε - 1 ≤ 0)
      rw [Real.mul_rpow zero_le_two hr0.le] at h3
      have h4 : (1 / 2 : ℝ) ≤ 2 ^ (ε - 1) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hr0.le (ε - 1))
      linarith
    have h6 : r ^ (1 + ε) = r ^ (ε - 1) * r ^ 2 := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
      norm_num
      ring_nf
    simp only [majorant, norm_one_sub_conj_mul_of_norm_eq_one a hζ, ← hC₂, ← hr, ← ht]
    rw [div_le_iff₀ (by positivity)]
    calc C₂ * c * (d ζ + η) ^ (1 + ε) * t
        ≤ C₂ * c * (16 * (r ^ (ε - 1) * r ^ 2)) * t := by
          rw [h6] at h1
          gcongr
      _ ≤ C₂ * c * (16 * (2 * ‖ζ - b‖ ^ (ε - 1) * r ^ 2)) * t := by gcongr
      _ = K * ‖ζ - b‖ ^ (ε - 1) * r ^ 2 := by rw [hK]; ring
  refine hmono.trans_eq ?_
  rw [← hbavg]
  exact Real.circleAverage_fun_smul (a := K) (f := fun ζ ↦ ‖ζ - b‖ ^ (ε - 1))

/-- A point `z` of the disk that is much closer to the circle than to `E` is far, in the
pseudohyperbolic distance, from the points `a` of the flower. -/
private theorem half_le_rho {c η : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 200) (hz𝔻 : z ∈ 𝔻)
    (hδD : 1 - ‖z‖ ≤ 3 * c * (infDist z E + η)) {a : ℂ} (ha𝔻 : a ∈ 𝔻)
    (hda : infDist a E ≤ 2 * (1 - ‖a‖)) (htη : η ≤ 1 - ‖a‖) : 1 / 2 ≤ HMD.rho a z := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha𝔻
  set t := 1 - ‖a‖ with ht
  have ht0 : 0 < t := sub_pos.2 ha1
  set δ := 1 - ‖z‖ with hδ
  set D := ‖1 - z * conj a‖
  have hD00 : 0 < D := norm_pos_iff.2 (by
    rw [mul_comm]
    exact HMD.one_sub_conj_mul_ne_zero ha𝔻 (ball_subset_closedBall hz𝔻))
  by_contra hlt
  rw [not_le] at hlt
  have h1 := HMD.one_sub_norm_mul_le ha𝔻 hz𝔻 hlt.le
  rw [← ht, ← hδ] at h1
  have h2 : ‖z - a‖ / D < 1 / 2 := by
    rw [HMD.rho, norm_div, norm_sub_rev] at hlt
    exact hlt
  rw [div_lt_iff₀ hD00] at h2
  have h3 : D ≤ 2 * t + ‖z - a‖ := by
    have h4 : 1 - z * conj a = (1 - a * conj a) + conj a * (a - z) := by ring
    have h5 : ‖1 - a * conj a‖ = 1 - ‖a‖ ^ 2 := by
      have h6 : 1 - ‖a‖ ^ 2 = t * (1 + ‖a‖) := by rw [ht]; ring
      rw [Complex.mul_conj', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real,
        Real.norm_of_nonneg (h6 ▸ mul_nonneg ht0.le (by positivity))]
    have h7 := norm_add_le (1 - a * conj a) (conj a * (a - z))
    rw [← h4, h5, norm_mul, RCLike.norm_conj, norm_sub_rev a] at h7
    have h8 := mul_le_of_le_one_left (norm_nonneg (z - a)) ha1.le
    have h9 : 1 - ‖a‖ ^ 2 ≤ 2 * t := by rw [ht]; nlinarith [sq_nonneg (1 - ‖a‖)]
    linarith
  have h10 : infDist z E ≤ 4 * t := by
    have h11 := infDist_le_add_norm_sub E z a
    linarith
  have := mul_le_mul_of_nonneg_left (show infDist z E + η ≤ 5 * t by linarith) hc0.le
  have := mul_le_mul_of_nonneg_right hc1 ht0.le
  linarith

/-- The size of the Green function away from its pole. -/
private theorem green_le_div {a : ℂ} (ha𝔻 : a ∈ 𝔻) (hz𝔻 : z ∈ 𝔻) (hρ : 1 / 2 ≤ HMD.rho a z) :
    HMD.green a z ≤ 8 * (1 - ‖z‖) * (1 - ‖a‖) / ‖1 - z * conj a‖ ^ 2 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha𝔻
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz𝔻
  set t := 1 - ‖a‖ with ht
  set δ := 1 - ‖z‖ with hδ
  set D := ‖1 - z * conj a‖ with hD
  have hD00 : 0 < D := norm_pos_iff.2 (by
    rw [mul_comm]
    exact HMD.one_sub_conj_mul_ne_zero ha𝔻 (ball_subset_closedBall hz𝔻))
  refine (HMD.green_le_of_le_rho ha𝔻 hz𝔻 (by norm_num) hρ).trans ?_
  rw [HMD.one_sub_rho_sq ha𝔻 hz𝔻, ← hD]
  have h1 : 1 - ‖a‖ ^ 2 ≤ 2 * t := by rw [ht]; nlinarith [sq_nonneg (1 - ‖a‖)]
  have h2 : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by rw [hδ]; nlinarith [sq_nonneg (1 - ‖z‖)]
  have h3 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h4 := mul_le_mul h1 h2 h3 (by positivity)
  rw [div_right_comm, div_le_div_iff_of_pos_right (by positivity)]
  linarith

/-- At a point of the boundary of the petal the Green function with a pole in the flower is at most
the Poisson integral of the majorant. -/
private theorem green_le_poissonInt_majorant {c η ε : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 200)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1) (hne : E.Nonempty)
    (hE : (E : Set ℂ) ⊆ sphere 0 1) (hzeq : 1 - ‖z‖ = c * (infDist z E + η) ^ (1 + ε)) {a : ℂ}
    (ha1 : ‖a‖ < 1) (hda : infDist a E ≤ 2 * (1 - ‖a‖)) (htη : η ≤ 1 - ‖a‖) :
    HMD.green a z ≤ poissonInt (majorant E c η ε a) z := by
  set C₂ : ℝ := 1152 * Real.pi with hC₂
  set t := 1 - ‖a‖ with ht
  have ht0 : 0 < t := sub_pos.2 ha1
  set d : ℂ → ℝ := fun z ↦ infDist z E with hd
  have hdz0 : 0 ≤ d z := infDist_nonneg
  have hD0 : 0 < d z + η := by linarith
  set δ := 1 - ‖z‖ with hδ
  have hδ0 : 0 < δ := hzeq ▸ mul_pos hc0 (Real.rpow_pos_of_pos hD0 _)
  have hz𝔻 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
  have hd2 : d z ≤ 2 := by
    obtain ⟨e, he⟩ := hne
    refine (infDist_le_dist_of_mem (Finset.mem_coe.2 he)).trans ?_
    rw [dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [mem_sphere_zero_iff_norm.1 (hE he)]
    linarith [mem_ball_zero_iff.1 hz𝔻]
  have hδD : δ ≤ 3 * c * (d z + η) := by
    have h1 := mul_le_mul_of_nonneg_left (rpow_one_add_le hε hε1 hD0.le (by linarith)) hc0.le
    linarith
  have hcD : c * (d z + η) ≤ 1 / 200 * (d z + η) := mul_le_mul_of_nonneg_right hc1 hD0.le
  have ha𝔻 : a ∈ 𝔻 := mem_ball_zero_iff.2 ha1
  set D := ‖1 - z * conj a‖ with hD
  have hDδ : δ ≤ D := by
    have h1 := norm_sub_norm_le (1 : ℂ) (z * conj a)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h1
    have h2 := mul_le_of_le_one_right (norm_nonneg z) ha1.le
    linarith
  have hD00 : 0 < D := hδ0.trans_le hDδ
  have hρ : 1 / 2 ≤ HMD.rho a z := half_le_rho hc0 hc1 hz𝔻 hδD ha𝔻 hda htη
  refine (green_le_div ha𝔻 hz𝔻 hρ).trans ?_
  rw [← ht, ← hδ, ← hD]
  have key : C₂ * δ * t / (36 * D ^ 2) / (4 * Real.pi) ≤ poissonInt (majorant E c η ε a) z := by
    refine le_poissonInt (circleIntegrable_majorant hε ha1) (fun ζ _ ↦ ?_) hz𝔻
      (Eventually.of_forall fun θ hθ ↦ ?_)
    · have : 0 ≤ d ζ + η := add_nonneg infDist_nonneg hη.le
      simp only [majorant, ← hC₂, ← ht]
      positivity
    set ζ := circleMap 0 1 θ with hζdef
    have hζ : ‖ζ‖ = 1 := by simp [hζdef]
    rw [← hδ] at hθ
    have hdζ : (d z + η) / 2 ≤ d ζ + η := by
      have h1 := infDist_le_add_norm_sub E z ζ
      rw [norm_sub_rev] at h1
      simp only [hd] at h1 hδD hcD ⊢
      linarith
    have h1 : δ / 4 ≤ c * (d ζ + η) ^ (1 + ε) := by
      have h2 := Real.rpow_le_rpow (by positivity) hdζ (by linarith : 0 ≤ 1 + ε)
      rw [Real.div_rpow hD0.le zero_le_two] at h2
      have h3 : (2 : ℝ) ^ (1 + ε) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two
          (by linarith : 1 + ε ≤ 2)).trans_eq ?_
        norm_num
      have h4 : (d z + η) ^ (1 + ε) / 4 ≤ (d ζ + η) ^ (1 + ε) :=
        (div_le_div_of_nonneg_left (Real.rpow_nonneg hD0.le _)
          (Real.rpow_pos_of_pos two_pos _) h3).trans h2
      have h5 := mul_le_mul_of_nonneg_left h4 hc0.le
      rw [hzeq]
      linear_combination h5
    have h6 : ‖1 - conj a * ζ‖ ≤ 3 * D := by
      have h7 : 1 - conj a * ζ = (1 - z * conj a) + conj a * (z - ζ) := by ring
      have h8 := norm_add_le (1 - z * conj a) (conj a * (z - ζ))
      rw [← h7, ← hD, norm_mul, RCLike.norm_conj, norm_sub_rev z] at h8
      have h9 := mul_le_of_le_one_left (norm_nonneg (ζ - z)) ha1.le
      linarith
    have h10 : 0 < ‖1 - conj a * ζ‖ := by
      rw [norm_one_sub_conj_mul_of_norm_eq_one a hζ]
      have := norm_sub_norm_le ζ a
      linarith
    simp only [majorant, ← hC₂, ← ht]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h11 : ‖1 - conj a * ζ‖ ^ 2 ≤ (3 * D) ^ 2 := by gcongr
    calc C₂ * δ * t * ‖1 - conj a * ζ‖ ^ 2 ≤ C₂ * δ * t * (3 * D) ^ 2 := by gcongr
      _ = C₂ * (δ / 4) * t * (36 * D ^ 2) := by ring
      _ ≤ C₂ * (c * (d ζ + η) ^ (1 + ε)) * t * (36 * D ^ 2) := by gcongr
      _ = C₂ * c * (d ζ + η) ^ (1 + ε) * t * (36 * D ^ 2) := by ring
  refine le_of_eq_of_le ?_ key
  rw [hC₂]
  field_simp
  ring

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
  obtain ⟨I₀, hI₀, hI⟩ := exists_circleAverage_rpow_sub_le hε hε1
  refine ⟨32 * (1152 * Real.pi) * (I₀ + 1), 1 / 200, by positivity, by norm_num,
    fun c hc E hne hE S hS η hη hηS ↦ ?_⟩
  obtain ⟨hc0, hc1⟩ := hc
  have hflower : ∀ a ∈ S, ‖a‖ < 1 ∧ infDist a E ≤ 2 * (1 - ‖a‖) := fun a ha ↦
    norm_lt_one_and_infDist_le_of_mem_flower (hS a ha)
  have hvint : ∀ a ∈ S, CircleIntegrable (majorant E c η ε a) 0 1 := fun a ha ↦
    circleIntegrable_majorant hε (hflower a ha).1
  have hvsum : CircleIntegrable (fun ζ ↦ ∑ a ∈ S, majorant E c η ε a ζ) 0 1 := by
    simpa only [Finset.sum_fn] using CircleIntegrable.sum S hvint
  refine ⟨fun a ha ↦ ?_, fun ζ ↦ ∑ a ∈ S, majorant E c η ε a ζ, hvsum, ?_, fun z hz ↦ ?_⟩
  · obtain ⟨ha1, hda⟩ := hflower a ha
    have htη := hηS a ha
    have ht1 : 1 - ‖a‖ ≤ 1 := by linarith [norm_nonneg a]
    have ht0 : 0 < 1 - ‖a‖ := sub_pos.2 ha1
    change c * (infDist a E + η) ^ (1 + ε) < 1 - ‖a‖
    have h0 : 0 ≤ infDist a E + η := add_nonneg infDist_nonneg hη.le
    have h1 := rpow_one_add_le hε hε1 h0 (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
    have h3 := mul_le_mul_of_nonneg_left
      (show infDist a E + η ≤ 3 * (1 - ‖a‖) by linarith) hc0.le
    have h4 := mul_le_mul_of_nonneg_right hc1 ht0.le
    linarith
  · -- the mean
    rw [Real.circleAverage_fun_sum hvint, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    obtain ⟨ha1, hda⟩ := hflower a ha
    refine (circleAverage_majorant_le hc0 hε hε1 hI ha1 hda hη (hηS a ha)).trans ?_
    have h1 : 0 ≤ 32 * (1152 * Real.pi) * c * (1 - ‖a‖) :=
      mul_nonneg (by positivity) (sub_nonneg.2 ha1.le)
    linear_combination h1
  · -- the frontier
    have hzeq := one_sub_norm_eq_of_mem_frontier_petal hε hz
    rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp [poissonInt, Real.circleAverage_def]
    have hη1 : η ≤ 1 := (hηS a₀ ha₀).trans (by linarith [norm_nonneg a₀])
    have hz𝔻 : z ∈ 𝔻 := by
      have h1 : 0 < c * (infDist z E + η) ^ (1 + ε) :=
        mul_pos hc0 (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos infDist_nonneg hη) _)
      exact mem_ball_zero_iff.2 (by linarith)
    rw [poissonInt_sum hvint hz𝔻]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    exact green_le_poissonInt_majorant hc0 hc1 hε hε1 hη hη1 hne hE hzeq (hflower a ha).1
      (hflower a ha).2 (hηS a ha)

/-! ## The theorem -/

/-- A holomorphic function in the disk can be divided by the polynomial with a finite set of its
zeros. -/
private theorem exists_eq_prod_sub_mul (hf : DifferentiableOn ℂ f 𝔻) (S : Finset ℂ)
    (hS : ∀ a ∈ S, a ∈ 𝔻 ∧ f a = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g 𝔻 ∧ ∀ z ∈ 𝔻, f z = (∏ a ∈ S, (z - a)) * g z := by
  have han := hf.analyticOnNhd isOpen_ball
  obtain ⟨g, hg, h⟩ := han.exists_eq_prod_pow_smul S (fun _ ↦ 1) fun a ha ↦ by
    rw [Nat.cast_one, Order.one_le_iff_ne_zero]
    exact analyticOrderAt_ne_zero.2 ⟨han a (hS a ha).1, (hS a ha).2⟩
  exact ⟨g, hg.differentiableOn, fun z _ ↦ by simpa using h z⟩

/-- After the zeros in `S` have been divided out and replaced by the factors `1 - ā z`, the
logarithm of the modulus grows by the sum of the Green functions with poles in `S`. -/
private theorem log_norm_mul_prod_eq {g : ℂ → ℂ} {S : Finset ℂ}
    (hfg : ∀ z ∈ 𝔻, f z = (∏ a ∈ S, (z - a)) * g z) (hz : z ∈ 𝔻) (hzS : z ∉ S)
    (hFz : g z * ∏ a ∈ S, (1 - conj a * z) ≠ 0) :
    f z ≠ 0 ∧ Real.log ‖g z * ∏ a ∈ S, (1 - conj a * z)‖ =
      Real.log ‖f z‖ + ∑ a ∈ S, HMD.green a z := by
  obtain ⟨hgz, hPz⟩ := mul_ne_zero_iff.1 hFz
  have hsub : ∀ a ∈ S, z - a ≠ 0 := fun a ha ↦ sub_ne_zero.2 fun h ↦ hzS (h ▸ ha)
  have hfz : f z ≠ 0 := by
    rw [hfg z hz]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 hsub) hgz
  refine ⟨hfz, ?_⟩
  have h1 : ∀ a ∈ S, HMD.green a z =
      Real.log ‖1 - conj a * z‖ - Real.log ‖z - a‖ := by
    intro a ha
    have h2 := Finset.prod_ne_zero_iff.1 hPz a ha
    rw [HMD.green, HMD.rho, norm_div, norm_sub_rev a, mul_comm z,
      Real.log_div (norm_ne_zero_iff.2 (hsub a ha)) (norm_ne_zero_iff.2 h2), neg_sub]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hfg z hz]
  rw [norm_mul, norm_mul, norm_prod, norm_prod,
    Real.log_mul (norm_ne_zero_iff.2 hgz)
      (Finset.prod_ne_zero_iff.2 fun a ha ↦ norm_ne_zero_iff.2
        (Finset.prod_ne_zero_iff.1 hPz a ha)),
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun a ha ↦ norm_ne_zero_iff.2 (hsub a ha))
      (norm_ne_zero_iff.2 hgz),
    Real.log_prod fun a ha ↦ norm_ne_zero_iff.2 (Finset.prod_ne_zero_iff.1 hPz a ha),
    Real.log_prod fun a ha ↦ norm_ne_zero_iff.2 (hsub a ha)]
  ring

/-- The value at the origin of the function without the zeros in `S`. -/
private theorem log_norm_apply_zero_eq {g : ℂ → ℂ} {S : Finset ℂ}
    (hfg : ∀ z ∈ 𝔻, f z = (∏ a ∈ S, (z - a)) * g z) (h0 : f 0 ≠ 0) (hS0 : ∀ a ∈ S, a ≠ 0) :
    g 0 ≠ 0 ∧ Real.log ‖g 0‖ = Real.log ‖f 0‖ + ∑ a ∈ S, Real.log (1 / ‖a‖) := by
  have h2 := hfg 0 (mem_ball_self one_pos)
  have hg0 : g 0 ≠ 0 := fun h ↦ h0 (by rw [h2, h, mul_zero])
  have hP : ∀ a ∈ S, ‖(0 : ℂ) - a‖ ≠ 0 := fun a ha ↦ by
    rw [zero_sub, norm_neg]
    exact norm_ne_zero_iff.2 (hS0 a ha)
  refine ⟨hg0, ?_⟩
  rw [h2, norm_mul, norm_prod,
    Real.log_mul (Finset.prod_ne_zero_iff.2 hP) (norm_ne_zero_iff.2 hg0),
    Real.log_prod hP]
  simp only [zero_sub, norm_neg, one_div, Real.log_inv, Finset.sum_neg_distrib]
  ring

/-- The maximum principle for a holomorphic function with a harmonic majorant on the frontier of a
set that contains the origin and whose closure is in the disk. -/
private theorem log_norm_apply_zero_le {F : ℂ → ℂ} {h : ℂ → ℝ} {Ω : Set ℂ} {M : ℝ}
    (hF : DifferentiableOn ℂ F 𝔻) (hF0 : F 0 ≠ 0) (hh : CircleIntegrable h 0 1)
    (hΩ : closure Ω ⊆ 𝔻) (h0 : (0 : ℂ) ∈ Ω)
    (hfront : ∀ z ∈ frontier Ω, F z ≠ 0 → Real.log ‖F z‖ ≤ M + poissonInt h z) :
    Real.log ‖F 0‖ ≤ M + Real.circleAverage h 0 1 := by
  obtain ⟨G, hG, hGre⟩ := exists_re_eq_poissonInt hh
  have hnorm : ∀ z ∈ 𝔻, ‖F z * exp (-G z)‖ = ‖F z‖ * Real.exp (-poissonInt h z) := fun z hz ↦ by
    simp only [norm_mul, norm_exp, neg_re, hGre z hz]
  have hmax : ‖F 0 * exp (-G 0)‖ ≤ Real.exp M := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z ↦ F z * exp (-G z))
      (isBounded_ball.subset (subset_closure.trans hΩ))
      ((hF.mul hG.neg.cexp).mono hΩ).diffContOnCl (fun z hz ↦ ?_) (subset_closure h0)
    rw [hnorm z (hΩ (frontier_subset_closure hz))]
    rcases eq_or_ne (F z) 0 with hFz | hFz
    · rw [hFz, norm_zero, zero_mul]
      positivity
    rw [← Real.exp_log (norm_pos_iff.2 hFz), ← Real.exp_add, Real.exp_le_exp]
    linarith [hfront z hz hFz]
  rw [hnorm 0 (hΩ (subset_closure h0)), poissonInt_zero, ← Real.exp_log (norm_pos_iff.2 hF0),
    ← Real.exp_add, Real.exp_le_exp] at hmax
  linarith

/-- On the frontier of `petal` the growth allowed in `B_τ` is controlled by the Poisson integral of
`log d(ζ, E)`. -/
private theorem mul_log_one_div_le_of_mem_frontier_petal (hτ : 0 < τ) {c η ε : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hε : 0 < ε) (hne : E.Nonempty) (hE : (E : Set ℂ) ⊆ sphere 0 1) (hz𝔻 : z ∈ 𝔻)
    (hz : z ∈ frontier (petal E c η ε)) :
    τ * Real.log (1 / (1 - ‖z‖)) ≤ τ * Real.log (1 / c) +
      -(τ * (1 + ε)) * poissonInt (fun ζ ↦ Real.log (infDist ζ E)) z := by
  have hzeq := one_sub_norm_eq_of_mem_frontier_petal hε hz
  have hD0 : 0 < infDist z E + η := add_pos_of_nonneg_of_pos infDist_nonneg hη
  have hd0 : 0 < infDist z E := by
    refine (E.finite_toSet.isClosed.notMem_iff_infDist_pos hne).1 fun hzE ↦ ?_
    exact (mem_ball_zero_iff.1 hz𝔻).ne (mem_sphere_zero_iff_norm.1 (hE hzE))
  have h2 : Real.log (1 / (1 - ‖z‖)) =
      Real.log (1 / c) - (1 + ε) * Real.log (infDist z E + η) := by
    rw [hzeq, one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_mul hc.ne' (Real.rpow_pos_of_pos hD0 _).ne', Real.log_rpow hD0]
    ring
  have h3 : Real.log (infDist z E) ≤ Real.log (infDist z E + η) :=
    Real.log_le_log hd0 (by linarith)
  have h4 := poissonInt_log_infDist_le hE hne hz𝔻
  have h7 := mul_le_mul_of_nonneg_left (h4.trans h3)
    (mul_nonneg hτ.le (by linarith : 0 ≤ 1 + ε))
  rw [h2]
  linear_combination h7

/-- Finitely many points of the disk stay away from the circle. -/
private theorem exists_pos_forall_le_one_sub_norm {S : Finset ℂ} (hS𝔻 : ∀ a ∈ S, a ∈ 𝔻) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ a ∈ S, η ≤ 1 - ‖a‖ := by
  set T : Finset ℝ := insert 1 (S.image fun a ↦ 1 - ‖a‖)
  have hTne : T.Nonempty := Finset.insert_nonempty _ _
  refine ⟨T.min' hTne, ?_, T.min'_le _ (Finset.mem_insert_self _ _),
    fun a ha ↦ T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))⟩
  refine (Finset.lt_min'_iff _ _).2 fun x hx ↦ ?_
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact one_pos
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  exact sub_pos.2 (mem_ball_zero_iff.1 (hS𝔻 a ha))

/-- The estimate behind Theorem 2.5: for `f ∈ B_τ` with `f(0) ≠ 0` and `τ' > τ`, the Blaschke sums
of finite sets of zeros in the flower of `E` are at most `τ' κ̂(E) + C`. -/
theorem exists_sum_log_le_entropy (hτ : 0 < τ) (hf : MemBergman τ f) (h0 : f 0 ≠ 0) {τ' : ℝ}
    (hτ' : τ < τ') :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ flower E ∧ f a = 0) →
        ∑ a ∈ S, Real.log (1 / ‖a‖) ≤ τ' * entropy E + C := by
  -- the parameters
  set ε : ℝ := min (1 / 2) ((τ' - τ) / (τ' + τ)) with hεdef
  have hτ'0 : 0 < τ' := hτ.trans hτ'
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.2 hτ') (add_pos hτ'0 hτ))
  have hε2 : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := hε2.trans (by norm_num)
  have hratio : τ * (1 + ε) ≤ τ' * (1 - ε) := by
    have h1 : ε ≤ (τ' - τ) / (τ' + τ) := min_le_right _ _
    rw [le_div_iff₀ (add_pos hτ'0 hτ)] at h1
    linear_combination h1
  obtain ⟨C, c₀, hC, hc₀, hgreen⟩ := exists_sum_green_le hε hε1
  set c : ℝ := min c₀ (min (ε / C) (1 / 8)) with hcdef
  have hc : 0 < c := lt_min hc₀ (lt_min (div_pos hε hC) (by norm_num))
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hc8 : c ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hCc : C * c ≤ ε := by
    have h1 : c ≤ ε / C := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hC] at h1
    linarith
  clear_value ε c
  obtain ⟨u, hu, -, hgrowth⟩ := exists_log_norm_le hf
  obtain ⟨CE, hCE⟩ := exists_neg_circleAverage_log_infDist_le
  set K : ℝ := τ * Real.log (1 / c) + Real.circleAverage u 0 1 + τ * (1 + ε) * CE -
    Real.log ‖f 0‖ with hK
  clear_value K
  refine ⟨K / (1 - ε), fun E hne hE S hS ↦ ?_⟩
  have hS𝔻 : ∀ a ∈ S, a ∈ 𝔻 := fun a ha ↦ (hS a ha).1.1
  have hS0 : ∀ a ∈ S, a ≠ 0 := fun a ha h ↦ h0 (h ▸ (hS a ha).2)
  obtain ⟨η, hη, hη1, hηS⟩ := exists_pos_forall_le_one_sub_norm hS𝔻
  obtain ⟨hSmem, v, hv, hvavg, hvf⟩ :=
    hgreen c ⟨hc, hcc₀⟩ E hne hE S (fun a ha ↦ (hS a ha).1) η hη hηS
  have hr : 0 < c * η ^ (1 + ε) := mul_pos hc (Real.rpow_pos_of_pos hη _)
  have hclos : closure (petal E c η ε) ⊆ 𝔻 :=
    (closure_minimal (petal_subset_closedBall hc.le hη.le hε) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have h0mem : (0 : ℂ) ∈ petal E c η ε := zero_mem_petal hc8 hη hη1 hε hε1 hne hE
  -- the function without the zeros
  obtain ⟨g, hg, hfg⟩ := exists_eq_prod_sub_mul hf.differentiableOn S
    fun a ha ↦ ⟨hS𝔻 a ha, (hS a ha).2⟩
  set F : ℂ → ℂ := fun z ↦ g z * ∏ a ∈ S, (1 - conj a * z) with hF
  have hFd : DifferentiableOn ℂ F 𝔻 :=
    hg.mul (DifferentiableOn.fun_finsetProd fun a _ ↦ by fun_prop)
  set L : ℝ := ∑ a ∈ S, Real.log (1 / ‖a‖)
  have hF0 : F 0 ≠ 0 ∧ Real.log ‖F 0‖ = Real.log ‖f 0‖ + L := by
    have h1 : F 0 = g 0 := by simp [hF]
    rw [h1]
    exact log_norm_apply_zero_eq hfg h0 hS0
  -- the majorant
  have hlogd := circleIntegrable_log_infDist E
  set h : ℂ → ℝ := fun ζ ↦ u ζ + v ζ + (-(τ * (1 + ε))) * Real.log (infDist ζ E) with hh
  have hlogd' : CircleIntegrable (fun ζ ↦ (-(τ * (1 + ε))) * Real.log (infDist ζ E)) 0 1 := by
    simpa only [CircleIntegrable] using IntervalIntegrable.const_mul hlogd (-(τ * (1 + ε)))
  have huv : CircleIntegrable (fun ζ ↦ u ζ + v ζ) 0 1 := by
    simpa only [CircleIntegrable] using IntervalIntegrable.add hu hv
  have hhint : CircleIntegrable h 0 1 := by
    simpa only [CircleIntegrable, hh] using IntervalIntegrable.add huv hlogd'
  -- the maximum principle
  have hmain : Real.log ‖F 0‖ ≤ τ * Real.log (1 / c) + Real.circleAverage h 0 1 := by
    refine log_norm_apply_zero_le hFd hF0.1 hhint hclos h0mem fun z hz hFz ↦ ?_
    have hz𝔻 : z ∈ 𝔻 := hclos (frontier_subset_closure hz)
    have hzS : z ∉ S := fun hzS ↦
      ((isOpen_petal E c η hε).frontier_eq ▸ hz).2 (hSmem z hzS)
    obtain ⟨hfz, hlog⟩ := log_norm_mul_prod_eq hfg hz𝔻 hzS hFz
    have h1 := hgrowth z hz𝔻 hfz
    have h2 := mul_log_one_div_le_of_mem_frontier_petal hτ hc hη hε hne hE hz𝔻 hz
    have h3 := hvf z hz
    rw [hh, poissonInt_add huv hlogd' hz𝔻, poissonInt_add hu hv hz𝔻, poissonInt_const_mul, hlog]
    linarith
  rw [hF0.2] at hmain
  have havg : Real.circleAverage h 0 1 = Real.circleAverage u 0 1 + Real.circleAverage v 0 1 +
      τ * (1 + ε) * -Real.circleAverage (fun ζ ↦ Real.log (infDist ζ E)) 0 1 := by
    have e1 : (fun ζ : ℂ ↦ (-(τ * (1 + ε))) * Real.log (infDist ζ E)) =
        fun ζ : ℂ ↦ (-(τ * (1 + ε))) • Real.log (infDist ζ E) := rfl
    rw [hh, Real.circleAverage_fun_add huv hlogd', Real.circleAverage_fun_add hu hv, e1,
      Real.circleAverage_fun_smul, smul_eq_mul]
    ring
  -- conclusion
  have hsum : ∑ a ∈ S, (1 - ‖a‖) ≤ L := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have := Real.log_le_sub_one_of_pos (norm_pos_iff.2 (hS0 a ha))
    rw [one_div, Real.log_inv]
    linarith
  have hsum0 : 0 ≤ ∑ a ∈ S, (1 - ‖a‖) :=
    Finset.sum_nonneg fun a ha ↦ sub_nonneg.2 (mem_ball_zero_iff.1 (hS𝔻 a ha)).le
  have hvL : Real.circleAverage v 0 1 ≤ ε * L :=
    hvavg.trans (mul_le_mul hCc hsum hsum0 hε.le)
  have hent := mul_le_mul_of_nonneg_left (hCE E hne hE)
    (mul_nonneg hτ.le (by linarith : 0 ≤ 1 + ε))
  have hκ := entropy_nonneg hE
  have hfinal : (1 - ε) * L ≤ (1 - ε) * (τ' * entropy E) + K := by
    have h1 := mul_le_mul_of_nonneg_right hratio hκ
    rw [havg] at hmain
    rw [hK]
    linear_combination hmain + hvL + hent + h1
  have h1ε : 0 < 1 - ε := by linarith
  refine le_of_mul_le_mul_left (hfinal.trans_eq ?_) h1ε
  rw [mul_add, mul_div_cancel₀ _ h1ε.ne']

/-- A function of `B_τ` that is not zero is, after division by a power of `z`, a function of
`B_τ` that does not vanish at the origin. -/
private theorem exists_memBergman_apply_zero_ne (hτ : 0 < τ) (hf : MemBergman τ f)
    (hf0 : ¬ EqOn f 0 𝔻) :
    ∃ g : ℂ → ℂ, MemBergman τ g ∧ g 0 ≠ 0 ∧ ∀ a ∈ 𝔻, a ≠ 0 → f a = 0 → g a = 0 := by
  have h𝔻0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have han : AnalyticOnNhd ℂ f 𝔻 := hf.differentiableOn.analyticOnNhd isOpen_ball
  have hnz : ¬ ∀ᶠ z in 𝓝 0, f z = 0 := fun h ↦
    hf0 (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected h𝔻0 h)
  obtain ⟨m, g₀, hg₀, hg₀0, heq⟩ :=
    (han 0 h𝔻0).exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  set g : ℂ → ℂ := fun z ↦ if z = 0 then g₀ 0 else f z / z ^ m with hg
  have hg0 : g 0 = g₀ 0 := by simp [hg]
  have hgne : ∀ z : ℂ, z ≠ 0 → g z = f z / z ^ m := fun z hz ↦ by simp [hg, hz]
  have hgd : DifferentiableOn ℂ g 𝔻 := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases eq_or_ne z 0 with rfl | hz0
    · have h1 : g =ᶠ[𝓝 0] g₀ := by
        filter_upwards [heq] with w hw
        rcases eq_or_ne w 0 with rfl | hw0
        · exact hg0
        rw [hgne w hw0, hw, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ hw0)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq h1
    · have h1 : g =ᶠ[𝓝 z] fun w ↦ f w / w ^ m := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw using hgne w hw
      exact ((hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).div
        (differentiableAt_id.pow m) (pow_ne_zero m hz0)).congr_of_eventuallyEq h1
  refine ⟨g, ⟨hgd, ?_⟩, hg0 ▸ hg₀0, fun a _ ha0 hfa ↦ by rw [hgne a ha0, hfa, zero_div]⟩
  -- the norm of `g`
  have hhalf : closedBall (0 : ℂ) (1 / 2) ⊆ 𝔻 := closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hgd.continuousOn.mono hhalf)
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((1 - ‖z‖) ^ (2 * τ - 1)) with hw
  set B : ℝ≥0∞ := ENNReal.ofReal (M ^ 2) * 2
  have hbound : ∀ z ∈ 𝔻, ‖g z‖ₑ ^ 2 * w z ≤
      (2 ^ m) ^ 2 * (‖f z‖ₑ ^ 2 * w z) + B := by
    intro z _
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · refine le_add_left (mul_le_mul' ?_ ?_)
      · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact hM z (mem_closedBall_zero_iff.2 h)
      · rw [hw, ← ENNReal.ofReal_ofNat 2]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 / 2 ≤ 1 - ‖z‖ := by linarith
        have h2 : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
        rcases le_total 0 (2 * τ - 1) with h3 | h3
        · exact (Real.rpow_le_one (by linarith) h2 h3).trans one_le_two
        refine (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 h3).trans ?_
        rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq
          (Real.rpow_one 2)
    · refine le_add_right ?_
      rw [← mul_assoc, ← mul_pow]
      gcongr
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) h)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgne z hz0, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 hz0) _),
        mul_right_comm, ← mul_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))
  have hC : ((2 : ℝ≥0∞) ^ m) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top
  refine (setLIntegral_mono' measurableSet_ball hbound).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hC, setLIntegral_const]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top hC.lt_top hf.norm_lt_top,
    ENNReal.mul_lt_top hBt.lt_top measure_ball_lt_top⟩

/-- If `f ∈ B_τ` vanishes on `Λ` and is not identically zero, then `D_K(Λ) ≤ τ`. -/
theorem korenblumDensity_le_of_memBergman (hτ : 0 < τ) (hf : MemBergman τ f)
    (hf0 : ¬ EqOn f 0 𝔻) (hΛ : ∀ a ∈ Λ, f a = 0) : korenblumDensity Λ ≤ ENNReal.ofReal τ := by
  obtain ⟨g, hg, hg0, hgf⟩ := exists_memBergman_apply_zero_ne hτ hf hf0
  refine ENNReal.le_of_forall_pos_le_add fun e he _ ↦ ?_
  set A : ℝ := τ + e with hA
  have hτA : τ < A := lt_add_of_pos_right _ (NNReal.coe_pos.2 he)
  have hA0 : 0 < A := hτ.trans hτA
  have hsum : ENNReal.ofReal A = ENNReal.ofReal τ + e := by
    rw [hA, ENNReal.ofReal_add hτ.le e.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [← hsum]
  obtain ⟨C, hC⟩ := exists_sum_log_le_entropy hτ hg hg0 hτA
  refine iInf_le_of_le A (iInf_le_of_le hA0 (iInf_le_of_le ⟨max C 0, fun E hne hE ↦ ?_⟩ le_rfl))
  set B : ℝ := max (A * entropy E + C) 0
  have hle : blaschkeSum Λ E ≤ ENNReal.ofReal B := by
    rw [blaschkeSum, tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have h𝔻 : ∀ a : (Λ ∩ flower E : Set ℂ), (a : ℂ) ∈ 𝔻 := fun a ↦ a.property.2.1
    have hnn : ∀ a ∈ s, 0 ≤ Real.log (1 / ‖(a : ℂ)‖) := by
      intro a _
      rw [one_div, Real.log_inv, neg_nonneg]
      exact Real.log_nonpos (norm_nonneg _) (mem_ball_zero_iff.1 (h𝔻 a)).le
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))
    set S := (s.image Subtype.val).filter (· ≠ 0) with hS
    have h1 : ∑ a ∈ s, Real.log (1 / ‖(a : ℂ)‖) = ∑ a ∈ S, Real.log (1 / ‖a‖) := by
      rw [hS, Finset.sum_filter_of_ne, Finset.sum_image Subtype.val_injective.injOn]
      intro a _ h ha
      exact h (by simp [ha])
    rw [h1]
    refine hC E hne hE S fun a ha ↦ ?_
    obtain ⟨ha1, ha0⟩ := Finset.mem_filter.1 ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha1
    exact ⟨b.property.2, hgf _ (h𝔻 b) ha0 (hΛ _ b.property.1)⟩
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) hle
  have h2 : B ≤ A * entropy E + max C 0 :=
    max_le (by linarith [le_max_left C 0])
      (add_nonneg (mul_nonneg hA0.le (entropy_nonneg hE)) (le_max_right _ _))
  linarith

/-- **Theorem 2.5**, first half (Korenblum, Seip): if `D_K(Λ) > τ`, then `Λ` is a uniqueness set for
`B_τ`. -/
theorem theorem2_5_uniqueness (hτ : 0 < τ) (h : ENNReal.ofReal τ < korenblumDensity Λ) :
    IsUniquenessBergman τ Λ := by
  intro f hf hΛ
  by_contra hf0
  exact (korenblumDensity_le_of_memBergman hτ hf hf0 hΛ).not_gt h

end DHM

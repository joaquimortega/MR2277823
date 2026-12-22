/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Defs
public import TauCeti.Analysis.Complex.Conformal.Poincare.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# The pseudohyperbolic distance, Möbius maps and the Green function of the disk

`HMD.mob a` is the involutive automorphism of the disk that exchanges `a` and `0`, and
`HMD.green a z = log (1 / ρ(a, z))` is the Green function of the disk with pole `a`.

## Implementation notes

* `ρ(z, w)` is `TauCeti.pseudoHyperbolicExpr w z` (`rho_eq_expr`). The strong triangle inequality,
  the invariance under Möbius maps and the description of the pseudohyperbolic disks as Euclidean
  disks are those of Tau Ceti; here they are written in terms of `rho`, `mob` and `pdisk`.
* `mob a` differs by the sign from the Möbius map of Tau Ceti; with this sign it is an involution.
* `one_sub_norm_ge` is the strong triangle inequality for the points `w`, `0` and `z`. The two
  forms used later, for a bound `t` of `ρ(z, w)`, are `one_sub_norm_mul_le` and
  `one_sub_norm_mul_half_le`.
* Finiteness of separated sets in compact subdisks uses total boundedness.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {a b z w : ℂ} {r s t : ℝ}

/-! ## The pseudohyperbolic distance -/

/-- `ρ` is the pseudohyperbolic expression of Tau Ceti. -/
private theorem rho_eq_expr (z w : ℂ) : rho z w = TauCeti.pseudoHyperbolicExpr w z := by
  rw [rho, TauCeti.pseudoHyperbolicExpr_def, norm_div, norm_div, norm_sub_rev,
    mul_comm (conj z)]

/-- The denominator of `ρ(a, z)` and of `mob a z` does not vanish on the closed disk. -/
theorem one_sub_conj_mul_ne_zero (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - conj a * z ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)

/-- `|1 - z ā| ≥ 1 - |a|` for `z` in the closed disk. -/
theorem one_sub_norm_le_norm_one_sub_mul_conj (hz : z ∈ closedBall (0 : ℂ) 1) (a : ℂ) :
    1 - ‖a‖ ≤ ‖1 - z * conj a‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (z * conj a)
  rw [norm_one, norm_mul, norm_conj] at h
  linarith [mul_le_of_le_one_left (norm_nonneg a) (mem_closedBall_zero_iff.1 hz)]

/-- `ρ` is symmetric. -/
theorem rho_comm (z w : ℂ) : rho z w = rho w z := by
  rw [rho_eq_expr, rho_eq_expr, TauCeti.pseudoHyperbolicExpr_comm]

/-- `ρ` is nonnegative. -/
theorem rho_nonneg (z w : ℂ) : 0 ≤ rho z w :=
  norm_nonneg _

/-- `ρ(z, z) = 0`. -/
@[simp]
theorem rho_self (z : ℂ) : rho z z = 0 := by
  simp [rho]

/-- `ρ(0, w) = |w|`. -/
@[simp]
theorem rho_zero_left (w : ℂ) : rho 0 w = ‖w‖ := by
  simp [rho]

/-- `ρ(z, 0) = |z|`. -/
@[simp]
theorem rho_zero_right (z : ℂ) : rho z 0 = ‖z‖ := by
  simp [rho]

/-- `ρ < 1` in the disk. -/
theorem rho_lt_one (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) : rho z w < 1 := by
  rw [rho_eq_expr]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hw hz

/-- `ρ² < 1` in the disk. -/
theorem rho_sq_lt_one (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) : rho z w ^ 2 < 1 :=
  pow_lt_one₀ (rho_nonneg z w) (rho_lt_one hz hw) two_ne_zero

/-- `ρ(a, z) = 1` for `z` on the unit circle. -/
theorem rho_eq_one_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) : rho a z = 1 := by
  have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', h1]; norm_num
  have hden : 1 - z * conj a = z * conj (z - a) := by rw [map_sub, mul_sub, hzz]
  have h0 : ‖a - z‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    exact (mem_ball_zero_iff.1 ha).ne h1
  rw [rho, norm_div, hden, norm_mul, h1, one_mul, norm_conj, norm_sub_rev z, div_self h0]

/-- `ρ(a, z) ≤ 1` for `z` in the closed disk. -/
theorem rho_le_one (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : rho a z ≤ 1 := by
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact (rho_lt_one ha (mem_ball_zero_iff.2 h)).le
  · exact (rho_eq_one_of_mem_sphere ha (mem_sphere_zero_iff_norm.2 h)).le

/-- `ρ(a, z) = 0` only for `z = a`. -/
theorem rho_eq_zero_iff (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    rho a z = 0 ↔ a = z := by
  rw [rho_eq_expr, TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.1 hz) (mem_ball_zero_iff.1 ha), eq_comm]

/-- `ρ(a, z) > 0` for `z ≠ a`. -/
theorem rho_pos (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) (h : a ≠ z) : 0 < rho a z :=
  (rho_nonneg a z).lt_of_ne' (mt (rho_eq_zero_iff ha hz).1 h)

/-- `1 - ρ(z, w)² = (1 - |z|²) (1 - |w|²) / |1 - w z̄|²`. -/
theorem one_sub_rho_sq (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    1 - rho z w ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - w * conj z‖ ^ 2 := by
  have hd : 1 - conj z * w ≠ 0 := one_sub_conj_mul_ne_zero hz (ball_subset_closedBall hw)
  rw [rho_eq_expr, TauCeti.one_sub_pseudoHyperbolicExpr_sq_of_den_ne_zero hd,
    mul_comm (conj z), mul_comm (1 - ‖w‖ ^ 2)]

/-- `ρ(a, ·)` is continuous on the closed disk. -/
theorem continuousOn_rho (ha : a ∈ 𝔻) : ContinuousOn (rho a) (closedBall (0 : ℂ) 1) := by
  unfold rho
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_).norm
  rw [mul_comm]
  exact one_sub_conj_mul_ne_zero ha hz

/-! ## Möbius maps -/

/-- The automorphism `z ↦ (a - z) / (1 - ā z)` of the disk. It is an involution and exchanges `a`
and `0`. -/
def mob (a z : ℂ) : ℂ :=
  (a - z) / (1 - conj a * z)

/-- `mob a` sends `a` to `0`. -/
@[simp]
theorem mob_self (a : ℂ) : mob a a = 0 := by
  simp [mob]

/-- `mob a` sends `0` to `a`. -/
@[simp]
theorem mob_zero (a : ℂ) : mob a 0 = a := by
  simp [mob]

/-- `|mob a z| = ρ(a, z)`. -/
theorem norm_mob (a z : ℂ) : ‖mob a z‖ = rho a z := by
  rw [mob, rho, mul_comm]

/-- `|mob a z| = ρ(z, a)`. -/
theorem norm_mob' (a z : ℂ) : ‖mob a z‖ = rho z a := by
  rw [norm_mob, rho_comm]

/-- `mob a` maps the disk to itself. -/
theorem mob_mem (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) : mob a z ∈ 𝔻 := by
  rw [mem_ball_zero_iff, norm_mob]
  exact rho_lt_one ha hz

/-- `mob a` and the Möbius map of Tau Ceti differ by the sign. -/
private theorem mob_eq_neg (a z : ℂ) : mob a z = -((z - a) / (1 - conj a * z)) := by
  rw [mob, ← neg_div, neg_sub]

/-- `mob a` is an involution of the closed disk. -/
theorem mob_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : mob a (mob a z) = z := by
  have h := TauCeti.unitDiscMoebiusFormula_neg_apply_unitDiscMoebiusFormula
    (one_sub_conj_mul_ne_zero ha hz) (one_sub_conj_mul_ne_zero ha (ball_subset_closedBall ha))
  rwa [← neg_neg ((z - a) / _), ← mob_eq_neg, mul_neg, ← sub_eq_add_neg, neg_add_eq_sub] at h

/-- `mob a` is injective in the disk. -/
theorem mob_injOn (ha : a ∈ 𝔻) : InjOn (mob a) 𝔻 :=
  LeftInvOn.injOn (f₁' := mob a) fun _ hz ↦ mob_mob ha (ball_subset_closedBall hz)

/-- `ρ` is invariant under Möbius maps. -/
theorem rho_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho (mob a z) (mob a w) = rho z w := by
  rw [rho_eq_expr, rho_eq_expr, mob_eq_neg, mob_eq_neg, ← neg_one_mul, ← neg_one_mul (_ / _),
    TauCeti.pseudoHyperbolicExpr_const_mul (by simp),
    TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one
      (mem_ball_zero_iff.1 ha) hw hz]

/-- A Möbius map can be moved from one argument of `ρ` to the other. -/
theorem rho_mob_left (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    rho (mob a z) w = rho z (mob a w) := by
  rw [← rho_mob_mob ha hz (mob_mem ha hw), mob_mob ha (ball_subset_closedBall hw)]

/-- `ρ(mob a z, a) = |z|`. -/
theorem rho_mob_self (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) : rho (mob a z) a = ‖z‖ := by
  rw [rho_mob_left ha hz ha, mob_self, rho_zero_right]

/-- `mob a` is analytic in the closed disk. -/
theorem analyticAt_mob (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) :
    AnalyticAt ℂ (mob a) z :=
  (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (one_sub_conj_mul_ne_zero ha hz)

/-- The strong triangle inequality for the pseudohyperbolic distance. -/
theorem rho_triangle (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ (rho z a + rho a w) / (1 + rho z a * rho a w) := by
  simpa only [rho_eq_expr, add_comm, mul_comm] using
    TauCeti.pseudoHyperbolicExpr_le_add_div_one_add_mul (mem_ball_zero_iff.1 hw)
      (mem_ball_zero_iff.1 hz) (mem_ball_zero_iff.1 ha)

/-- The triangle inequality for the pseudohyperbolic distance. -/
theorem rho_le_add (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (ha : a ∈ 𝔻) :
    rho z w ≤ rho z a + rho a w := by
  simpa only [rho_eq_expr, add_comm] using
    TauCeti.pseudoHyperbolicExpr_triangle (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hz)
      (mem_ball_zero_iff.1 ha)

/-- Points at pseudohyperbolic distance `ρ` have comparable distances to the circle. -/
theorem one_sub_norm_ge (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    (1 - ‖z‖) * ((1 - rho z w) / (1 + rho z w)) ≤ 1 - ‖w‖ := by
  have h := rho_triangle hw (mem_ball_self one_pos) hz
  rw [rho_zero_right, rho_zero_right, rho_comm w z] at h
  have hz1 := mem_ball_zero_iff.1 hz
  have h0 := rho_nonneg z w
  have h1 := rho_lt_one hz hw
  have hD : 0 < 1 + rho z w * ‖z‖ := by positivity
  rw [le_div_iff₀ hD] at h
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have h2 : (1 - ‖z‖) * (1 - rho z w) ≤ (1 - ‖w‖) * (1 + rho z w * ‖z‖) := by
    linear_combination h
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact add_le_add_right (mul_le_of_le_one_right h0 hz1.le) 1
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 hw).le

/-- If `ρ(z, w) ≤ t`, then `1 - |w| ≥ (1 - |z|) (1 - t) / (1 + t)`. -/
theorem one_sub_norm_mul_le (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : rho z w ≤ t) :
    (1 - ‖z‖) * ((1 - t) / (1 + t)) ≤ 1 - ‖w‖ := by
  have h0 := rho_nonneg z w
  refine (mul_le_mul_of_nonneg_left ?_ ?_).trans (one_sub_norm_ge hz hw)
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 hz).le

/-- If `ρ(z, w) ≤ t ≤ 1`, then `1 - |w| ≥ (1 - |z|) (1 - t) / 2`. -/
theorem one_sub_norm_mul_half_le (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : rho z w ≤ t) (ht : t ≤ 1) :
    (1 - ‖z‖) * ((1 - t) / 2) ≤ 1 - ‖w‖ := by
  have h0 := (rho_nonneg z w).trans h
  refine (mul_le_mul_of_nonneg_left ?_ ?_).trans (one_sub_norm_mul_le hz hw h)
  · exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  · exact sub_nonneg.2 (mem_ball_zero_iff.1 hz).le

/-- If the distances of `z` and `w` to the circle differ by a factor `2`, then `ρ(z, w) ≥ 1/3`. -/
theorem one_third_le_rho (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) (h : 2 * (1 - ‖z‖) ≤ 1 - ‖w‖) :
    1 / 3 ≤ rho z w := by
  have h1 := one_sub_norm_ge hw hz
  rw [rho_comm w z, mul_div_assoc', div_le_iff₀ (by linarith [rho_nonneg z w])] at h1
  have hw1 : 0 < 1 - ‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw)
  have h2 : (1 - ‖w‖) * (2 * (1 - rho z w)) ≤ (1 - ‖w‖) * (1 + rho z w) := by
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + rho z w by
      linarith [rho_nonneg z w])]
  linarith [le_of_mul_le_mul_left h2 hw1]

/-! ## Pseudohyperbolic disks are Euclidean disks -/

/-- The closed pseudohyperbolic disk `D(a, r)` is a closed Euclidean disk. -/
theorem pdisk_eq_closedBall (ha : a ∈ 𝔻) (hr : 0 ≤ r) (hr1 : r < 1) :
    pdisk a r = closedBall (((1 - r ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2) : ℝ) * a)
      (r * (1 - ‖a‖ ^ 2) / (1 - r ^ 2 * ‖a‖ ^ 2)) := by
  have ha1 := mem_ball_zero_iff.1 ha
  rw [← real_smul, ← TauCeti.pseudoHyperbolicCenter_def, ← TauCeti.pseudoHyperbolicRadius_def,
    ← TauCeti.sep_ball_pseudoHyperbolicExpr_le_eq_closedBall ha1
      (TauCeti.one_sub_sq_mul_sq_norm_pos ha1 (by linarith) hr1.le) hr1]
  simp only [pdisk, rho_eq_expr]

/-- The pseudohyperbolic disks of radius less than `1` are closed. -/
theorem isClosed_pdisk (ha : a ∈ 𝔻) (hr1 : r < 1) : IsClosed (pdisk a r) := by
  rcases lt_or_ge r 0 with hr | hr
  · have : pdisk a r = ∅ :=
      eq_empty_of_forall_notMem fun w hw ↦ absurd (hw.2.trans_lt hr) (rho_nonneg a w).not_gt
    rw [this]
    exact isClosed_empty
  · rw [pdisk_eq_closedBall ha hr hr1]
    exact isClosed_closedBall

/-! ## The Green function -/

/-- The Green function `G_a(z) = log (1 / ρ(a, z))` of the disk. -/
def green (a z : ℂ) : ℝ :=
  -Real.log (rho a z)

/-- The Green function is symmetric. -/
theorem green_comm (a z : ℂ) : green a z = green z a := by
  rw [green, green, rho_comm]

/-- The Green function is nonnegative in the closed disk. -/
theorem green_nonneg (ha : a ∈ 𝔻) (hz : z ∈ closedBall (0 : ℂ) 1) : 0 ≤ green a z :=
  neg_nonneg.2 (Real.log_nonpos (rho_nonneg a z) (rho_le_one ha hz))

/-- The Green function vanishes on the unit circle. -/
theorem green_eq_zero_of_mem_sphere (ha : a ∈ 𝔻) (hz : z ∈ sphere (0 : ℂ) 1) :
    green a z = 0 := by
  rw [green, rho_eq_one_of_mem_sphere ha hz, Real.log_one, neg_zero]

/-- The Green function is invariant under Möbius maps. -/
theorem green_mob_mob (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hw : w ∈ 𝔻) :
    green (mob a z) (mob a w) = green z w := by
  rw [green, green, rho_mob_mob ha hz hw]

/-- The Green function is harmonic outside its pole. -/
theorem harmonicOnNhd_green (ha : a ∈ 𝔻) : HarmonicOnNhd (green a) (𝔻 \ {a}) := by
  intro z hz
  set f : ℂ → ℂ := fun w ↦ 1 - conj a * w
  set g : ℂ → ℂ := fun w ↦ w - a
  have hfa : AnalyticAt ℂ f z := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hga : AnalyticAt ℂ g z := analyticAt_id.sub analyticAt_const
  have hfz : f z ≠ 0 := one_sub_conj_mul_ne_zero ha (ball_subset_closedBall hz.1)
  have hgz : g z ≠ 0 := sub_ne_zero.2 hz.2
  have h := (hfa.harmonicAt_log_norm hfz).sub (hga.harmonicAt_log_norm hgz)
  refine (harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hfa.continuousAt.eventually_ne hfz, hga.continuousAt.eventually_ne hgz]
    with w h1 h2
  rw [Pi.sub_apply, green, rho, norm_div, mul_comm w, norm_sub_rev a,
    Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), neg_sub]

/-- The Green function is continuous in the closed disk outside its pole. -/
theorem continuousOn_green (ha : a ∈ 𝔻) :
    ContinuousOn (green a) (closedBall (0 : ℂ) 1 \ {a}) := by
  refine (((continuousOn_rho ha).mono sdiff_subset).log fun z hz ↦ ?_).neg
  exact (rho_pos ha hz.1 (Ne.symm hz.2)).ne'

/-- A finite sum of Green functions is harmonic outside the poles. -/
theorem harmonicOnNhd_sum_green {U : Set ℂ} {F : Finset ℂ} (hF : ∀ a ∈ F, a ∈ 𝔻) (hU : U ⊆ 𝔻)
    (hFU : ∀ a ∈ F, a ∉ U) : HarmonicOnNhd (fun w ↦ ∑ a ∈ F, green a w) U :=
  HarmonicOnNhd.sum fun a ha ↦ (harmonicOnNhd_green (hF a ha)).mono fun _ hw ↦
    ⟨hU hw, fun h ↦ hFU a ha (mem_singleton_iff.1 h ▸ hw)⟩

/-- A finite sum of Green functions is continuous in the closed disk outside the poles. -/
theorem continuousOn_sum_green {U : Set ℂ} {F : Finset ℂ} (hF : ∀ a ∈ F, a ∈ 𝔻)
    (hU : U ⊆ closedBall 0 1) (hFU : ∀ a ∈ F, a ∉ U) :
    ContinuousOn (fun w ↦ ∑ a ∈ F, green a w) U :=
  continuousOn_finsetSum _ fun a ha ↦ (continuousOn_green (hF a ha)).mono fun _ hw ↦
    ⟨hU hw, fun h ↦ hFU a ha (mem_singleton_iff.1 h ▸ hw)⟩

/-- `1 - ρ ≤ log (1/ρ)`. -/
theorem one_sub_rho_le_green (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : a ≠ z) :
    1 - rho a z ≤ green a z := by
  have := Real.log_le_sub_one_of_pos (rho_pos ha (ball_subset_closedBall hz) h)
  rw [green]
  linarith

/-- `log (1/ρ) ≤ (1 - ρ) + (1 - ρ)² / ρ`. -/
theorem green_le (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    green a z ≤ (1 - rho a z) + (1 - rho a z) ^ 2 / rho a z := by
  rcases eq_or_ne a z with rfl | h
  · simp [green]
  have h0 := rho_pos ha (ball_subset_closedBall hz) h
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at this
  refine this.trans_eq ?_
  field_simp
  ring

/-- `log (1/ρ) ≤ (1 - ρ²) / δ` if `ρ ≥ δ`. -/
theorem green_le_of_le_rho (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (hs : 0 < s) (h : s ≤ rho a z) :
    green a z ≤ (1 - rho a z ^ 2) / s := by
  have h0 : 0 < rho a z := hs.trans_le h
  have h1 := rho_le_one ha (ball_subset_closedBall hz)
  have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
  rw [Real.log_inv] at this
  calc green a z ≤ (rho a z)⁻¹ - 1 := this
    _ = (1 - rho a z) / rho a z := by field_simp
    _ ≤ (1 - rho a z ^ 2) / s := by
      refine div_le_div₀ ?_ ?_ hs h
      · exact sub_nonneg.2 (pow_le_one₀ h0.le h1)
      · exact sub_le_sub_left (pow_le_of_le_one h0.le h1 two_ne_zero) 1

/-! ## Separated sequences -/

/-- A separated sequence has finitely many points in each disk `|z| ≤ s`, `s < 1`. -/
theorem IsSeparatedSeq.finite_inter_closedBall {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hs : s < 1) :
    (Λ ∩ closedBall 0 s).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ.separated
  set t := max s 0 with ht
  have ht0 : 0 ≤ t := le_max_right _ _
  have ht1 : t < 1 := max_lt hs one_pos
  refine Finite.subset ?_ (inter_subset_inter_right Λ (closedBall_subset_closedBall
    (le_max_left s 0)))
  rw [← ht]
  set ε := δ * (1 - t ^ 2)
  have ht2 : 0 < 1 - t ^ 2 := sub_pos.2 (pow_lt_one₀ ht0 ht1 two_ne_zero)
  have hε0 : 0 < ε := mul_pos hδ ht2
  have htb : TotallyBounded (Λ ∩ closedBall (0 : ℂ) t) :=
    (isCompact_closedBall (0 : ℂ) t).totallyBounded.subset inter_subset_right
  obtain ⟨F, hF, hcov⟩ := Metric.totallyBounded_iff.1 htb (ε / 2) (half_pos hε0)
  have hsub : ∀ c : ℂ, (Λ ∩ closedBall 0 t ∩ ball c (ε / 2)).Subsingleton := by
    rintro c x ⟨⟨hx, hxt⟩, hxc⟩ y ⟨⟨hy, hyt⟩, hyc⟩
    by_contra hxy
    have hxy' : dist x y < ε := by
      have := dist_triangle_right x y c
      rw [mem_ball] at hxc hyc
      linarith
    have hlow : 1 - t ^ 2 ≤ ‖1 - y * conj x‖ := by
      refine le_trans ?_ (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, norm_conj, sq]
      exact sub_le_sub_left (mul_le_mul (mem_closedBall_zero_iff.1 hyt)
        (mem_closedBall_zero_iff.1 hxt) (norm_nonneg _) ht0) 1
    have h := hsep x hx y hy hxy
    rw [rho, norm_div, le_div_iff₀ (ht2.trans_le hlow)] at h
    rw [dist_eq_norm] at hxy'
    exact hxy'.not_ge ((mul_le_mul_of_nonneg_left hlow hδ.le).trans h)
  refine (hF.biUnion fun c _ ↦ (hsub c).finite).subset fun x hx ↦ ?_
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨c, hc, hx, hxc⟩

/-- Separated sequences are countable. -/
theorem IsSeparatedSeq.countable {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) : Λ.Countable := by
  have h : ∀ n : ℕ, (Λ ∩ closedBall 0 (1 - 1 / (n + 1))).Countable := fun n ↦
    (hΛ.finite_inter_closedBall (sub_lt_self _ Nat.one_div_pos_of_nat)).countable
  refine (countable_iUnion h).mono fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 (hΛ.subset ha)))
  refine mem_iUnion.2 ⟨n, ha, mem_closedBall_zero_iff.2 ?_⟩
  linarith

/-- A separated sequence has finitely many points in each pseudohyperbolic disk. -/
theorem IsSeparatedSeq.finite_setOf_rho_lt {Λ : Set ℂ} (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻)
    (hr : r < 1) : {a | a ∈ Λ ∧ rho a z < r}.Finite := by
  set m := (1 - ‖z‖) * ((1 - r) / 2) with hm
  have hz1 : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hm0 : 0 < m := mul_pos hz1 (half_pos (sub_pos.2 hr))
  refine (hΛ.finite_inter_closedBall (sub_lt_self 1 hm0)).subset fun a ha ↦
    ⟨ha.1, mem_closedBall_zero_iff.2 ?_⟩
  have haD := hΛ.subset ha.1
  linarith [one_sub_norm_mul_half_le hz haD (rho_comm a z ▸ ha.2.le) hr.le]

end HMD

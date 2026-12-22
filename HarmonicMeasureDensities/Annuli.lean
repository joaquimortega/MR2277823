/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Champagne
public import HarmonicMeasureDensities.Density

/-!
# The common setting of the four parts of the proof of Theorem 3.1

The finitely many bubbles of radius `1 - r` with centres in `1/2 < |a| < r`, the radii
`s_j = 1 - e^{-jx}`, the comparison principle on the part of the domain inside `|z| < s`, and the
finite sums of Green functions of the centres.

## Implementation notes

* The proof cuts the disk `|z| ≤ r` into a fixed number `n` of annuli, so `1 - r = e^{-nx}` with
  `x = log (1 / (1 - r)) / n`. The hypothesis `3 log 2 ≤ x` makes consecutive circles far apart.
* `holes S r` is `localChampagne Λ 0 r` written with the finite set `S` of its centres.
* The estimates of sums of Green functions of `HarmonicMeasureDensities.Density` are used for a
  fixed `Λ`, through the predicates `DiskSumLE`, `AnnulusSumLE` and `LEAnnulusSum`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {S F : Finset ℂ} {a b z : ℂ} {r s x δ δ₀ α C₀ : ℝ} {u v : ℂ → ℝ}

/-! ## The radii of the annuli -/

/-- The radius `s_j = 1 - e^{-jx}` of the `j`-th circle. -/
def level (x : ℝ) (j : ℕ) : ℝ := 1 - Real.exp (-(j * x))

/-- `e^{-x} ≤ 1/8` if `x ≥ 3 log 2`. -/
theorem exp_neg_le_eighth (hx : 3 * Real.log 2 ≤ x) : Real.exp (-x) ≤ 1 / 8 := by
  have h8 : Real.exp (-(3 * Real.log 2)) = 1 / 8 := by
    rw [Real.exp_neg, show (3 : ℝ) * Real.log 2 = (3 : ℕ) * Real.log 2 by norm_num,
      Real.exp_natCast_mul, Real.exp_log two_pos]
    norm_num
  rw [← h8]
  exact Real.exp_le_exp.2 (by linarith)

/-- `e^{-(j+1)x} = e^{-jx} e^{-x}`. -/
theorem exp_level_succ (x : ℝ) (j : ℕ) :
    Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) = Real.exp (-(j * x)) * Real.exp (-x) := by
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- `e^{-(j+1)x} ≤ e^{-jx} / 8`. -/
theorem exp_level_succ_le (hx : 3 * Real.log 2 ≤ x) (j : ℕ) :
    Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) ≤ Real.exp (-(j * x)) / 8 := by
  rw [exp_level_succ, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (exp_neg_le_eighth hx) (Real.exp_pos _).le

/-- `e^{-jx} ≤ 1` for `x ≥ 0`. -/
theorem exp_level_le_one (hx : 0 ≤ x) (j : ℕ) : Real.exp (-(j * x)) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg j.cast_nonneg hx))

/-- `e^{-jx}` is nonincreasing in `j` for `x ≥ 0`. -/
theorem exp_level_anti (hx : 0 ≤ x) {i j : ℕ} (h : i ≤ j) :
    Real.exp (-(j * x)) ≤ Real.exp (-(i * x)) :=
  Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) hx))

/-- The radii are nondecreasing. -/
theorem level_mono (hx : 0 ≤ x) {i j : ℕ} (h : i ≤ j) : level x i ≤ level x j :=
  sub_le_sub_left (exp_level_anti hx h) 1

/-- `s_0 = 0`. -/
@[simp]
theorem level_zero (x : ℝ) : level x 0 = 0 := by simp [level]

/-- The radii are less than `1`. -/
theorem level_lt_one (x : ℝ) (j : ℕ) : level x j < 1 := sub_lt_self _ (Real.exp_pos _)

/-- The radii are nonnegative. -/
theorem level_nonneg (hx : 0 ≤ x) (j : ℕ) : 0 ≤ level x j := sub_nonneg.2 (exp_level_le_one hx j)

/-- If `1 - r = e^{-nx}`, the last radius is `r`. -/
theorem level_eq {n : ℕ} (hr : 1 - r = Real.exp (-(n * x))) : level x n = r := by
  rw [level, ← hr, sub_sub_cancel]

/-- `e^{-(j+1)x} ≤ 1/8`. -/
theorem exp_level_succ_le_eighth (hx : 3 * Real.log 2 ≤ x) (j : ℕ) :
    Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) ≤ 1 / 8 := by
  have hx0 : 0 ≤ x := by linarith [Real.log_pos one_lt_two]
  exact (exp_level_succ_le hx j).trans
    (div_le_div_of_nonneg_right (exp_level_le_one hx0 j) (by norm_num))

/-- `log (c e^{-ix} / (d e^{-jx})) = log (c / d) + (j - i) x`. -/
theorem log_exp_ratio {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : ℝ) (i j : ℕ) :
    Real.log ((c * Real.exp (-(i * x))) / (d * Real.exp (-(j * x)))) =
      Real.log (c / d) + ((j : ℝ) - i) * x := by
  rw [mul_div_mul_comm, Real.log_mul (div_ne_zero hc.ne' hd.ne')
    (div_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _)), ← Real.exp_sub, Real.log_exp]
  ring

/-- `log ((1 - s_j) / (1 - s_{j+1})) = x`. -/
theorem log_level_ratio (x : ℝ) (j : ℕ) :
    Real.log ((1 - level x j) / (1 - level x (j + 1))) = x := by
  have h := log_exp_ratio one_pos one_pos x j (j + 1)
  rw [div_one, Real.log_one, one_mul, one_mul] at h
  rw [level, level, sub_sub_cancel, sub_sub_cancel, h]
  push_cast
  ring

/-- `1 - r = e^{-nx}` for `x = log (1 / (1 - r)) / n`. -/
theorem one_sub_eq_exp {n : ℕ} (hn : 0 < n) (hr : r < 1) :
    1 - r = Real.exp (-(n * (Real.log (1 / (1 - r)) / n))) := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), one_div, Real.log_inv, neg_neg,
    Real.exp_log (sub_pos.2 hr)]

/-- Every radius `r` close to `1` has a large `a_r = log (1 / (1 - r))`. -/
theorem exists_radius_of_le_log (A₀ : ℝ) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, A₀ ≤ Real.log (1 / (1 - r)) := by
  set A := max A₀ 1
  have h1 : Real.exp (-A) < 1 / 2 := by
    have h2 : Real.exp (-A) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (neg_le_neg (le_max_right _ _))
    exact h2.trans_lt (Real.exp_neg_one_lt_d9.trans (by norm_num))
  refine ⟨1 - Real.exp (-A), ⟨by linarith, by linarith [Real.exp_pos (-A)]⟩, fun r hr ↦ ?_⟩
  have hr1 : 0 < 1 - r := by linarith [hr.2]
  have h3 : 1 - r ≤ Real.exp (-A) := by linarith [hr.1]
  have h4 := Real.log_le_log hr1 h3
  rw [Real.log_exp] at h4
  rw [one_div, Real.log_inv]
  linarith [le_max_left A₀ 1]

/-- `e^{-t / (1 - t)} ≤ 1 - t` for `t < 1`. -/
theorem exp_neg_div_le_one_sub {t : ℝ} (ht : t < 1) : Real.exp (-(t / (1 - t))) ≤ 1 - t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 := Real.add_one_le_exp (t / (1 - t))
  have h3 : t / (1 - t) + 1 = (1 - t)⁻¹ := by
    field_simp
    ring
  rw [h3] at h2
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ h1 h2

/-- Harmonic measure is at most `1`, also where it is not defined. -/
theorem measureReal_harmonicMeasure_le_one (Ω A : Set ℂ) (z : ℂ) :
    (harmonicMeasure Ω z).real A ≤ 1 := by
  rw [harmonicMeasure]
  split_ifs with h
  · have := h.choose_spec.isProbabilityMeasure
    exact measureReal_le_one
  · simp

/-! ## The bubbles -/

/-- The domain `𝔻` minus the bubbles of radius `1 - r` around the points of `S`. -/
abbrev holes (S : Finset ℂ) (r : ℝ) : Set ℂ := champagne (S : Set ℂ) fun _ ↦ 1 - r

/-- There are finitely many centres in `1/2 < |a| < r`. -/
theorem exists_centres (hδ : 0 < δ) (hΛ : SepBy δ Λ) (hr1 : r < 1) :
    ∃ S : Finset ℂ, ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r := by
  have hfin : {a | a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r}.Finite := by
    refine ((hΛ.isSeparatedSeq hδ).finite_inter_closedBall hr1).subset fun a ha ↦ ?_
    exact ⟨ha.1, mem_closedBall_zero_iff.2 ha.2.2.le⟩
  exact ⟨hfin.toFinset, fun a ↦ hfin.mem_toFinset⟩

/-- `Ω(Λ; 0, r)` is the domain with finitely many bubbles. -/
theorem localChampagne_zero_eq (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) :
    localChampagne Λ 0 r = holes S r := by
  have h : {a | a ∈ Λ ∧ 1 / 2 < rho a 0 ∧ rho a 0 < r} = (S : Set ℂ) := by
    ext a
    simp only [mem_ofPred_eq, rho_zero_right, Finset.mem_coe, hS]
  rw [localChampagne, h]

/-- The centre `0` is outside the bubbles. -/
theorem zero_mem_holes (hS : ∀ a ∈ S, 1 / 2 < ‖a‖) (hr : 1 / 2 < r) : (0 : ℂ) ∈ holes S r := by
  refine mem_champagne.2 ⟨mem_ball_self one_pos, fun a ha ↦ ?_⟩
  rw [rho_zero_right]
  linarith [hS a ha]

/-- A point of the closure of the domain is in the closed disk. -/
theorem norm_le_one_of_mem_holes (hz : z ∈ closure (holes S r)) : ‖z‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (closure_champagne_subset _ _ hz)

/-- The harmonic measure of the exterior boundary as a solution of the Dirichlet problem, in the
form used below. -/
theorem exists_holes_solution (hSD : (S : Set ℂ) ⊆ 𝔻) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (holes S r) ∧ ContinuousOn u (closure (holes S r)) ∧
      (∀ z ∈ closure (holes S r), 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ closure (holes S r), ‖z‖ = 1 → u z = 1) ∧
      (∀ z ∈ closure (holes S r), ∀ a ∈ S, rho a z = 1 - r → u z = 0) ∧
      ∀ z ∈ holes S r, (harmonicMeasure (holes S r) z).real (sphere (0 : ℂ) 1) = u z := by
  obtain ⟨u, h1, h2, h3, h4, h5, h6⟩ := exists_outer_solution (r := fun _ ↦ 1 - r)
    S.finite_toSet hSD (fun _ _ ↦ by linarith) (fun _ _ ↦ by linarith)
  exact ⟨u, h1, h2, h3, fun z hz h ↦ h4 z hz (mem_sphere_zero_iff_norm.2 h), h5, h6⟩

/-- A boundary point of the domain is on the unit circle or on the boundary of a bubble. -/
theorem mem_frontier_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr0 : 0 < r)
    (hz : z ∈ frontier (holes S r)) : ‖z‖ = 1 ∨ ‖z‖ < 1 ∧ ∃ a ∈ S, rho a z = 1 - r := by
  rcases mem_frontier_champagne (isSeparatedSeq_of_finite S.finite_toSet hSD)
      (c := 1 - r) (by linarith) (fun _ _ ↦ le_rfl) hz with h | ⟨h, a, ha, h'⟩
  · exact Or.inl (mem_sphere_zero_iff_norm.1 h)
  · exact Or.inr ⟨mem_ball_zero_iff.1 h, a, ha, h'⟩

/-- The domain is open. -/
theorem isOpen_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr0 : 0 < r) : IsOpen (holes S r) :=
  isOpen_champagne (isSeparatedSeq_of_finite S.finite_toSet hSD) (c := 1 - r) (by linarith)
    (fun _ _ ↦ le_rfl)

/-- The comparison principle on the whole domain: it is enough to compare on the unit circle and
on the boundaries of the bubbles. -/
theorem le_on_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr0 : 0 < r)
    (hu : HarmonicOnNhd u (holes S r)) (huc : ContinuousOn u (closure (holes S r)))
    (hv : HarmonicOnNhd v (holes S r)) (hvc : ContinuousOn v (closure (holes S r)))
    (hcirc : ∀ z ∈ closure (holes S r), ‖z‖ = 1 → u z ≤ v z)
    (hbub : ∀ z ∈ closure (holes S r), ‖z‖ < 1 → ∀ a ∈ S, rho a z = 1 - r → u z ≤ v z) :
    ∀ z ∈ closure (holes S r), u z ≤ v z := by
  refine le_of_le_frontier (isOpen_holes hSD hr0) (isBounded_champagne _ _) hu huc hv hvc
    fun z hz ↦ ?_
  have hzc := frontier_subset_closure hz
  rcases mem_frontier_holes hSD hr0 hz with h | ⟨h, a, ha, h'⟩
  · exact hcirc z hzc h
  · exact hbub z hzc h a ha h'

/-- The comparison principle on the part of the domain inside `|z| < s`, where `s < 1`. -/
theorem le_on_holes_level (hSD : (S : Set ℂ) ⊆ 𝔻) (hr0 : 0 < r) (hs0 : 0 < s) (hs : s < 1)
    (hu : HarmonicOnNhd u (holes S r)) (huc : ContinuousOn u (closure (holes S r)))
    (hv : HarmonicOnNhd v (holes S r)) (hvc : ContinuousOn v (closure (holes S r)))
    (hcirc : ∀ z ∈ closure (holes S r), ‖z‖ = s → u z ≤ v z)
    (hbub : ∀ z ∈ closure (holes S r), ‖z‖ ≤ s → ∀ a ∈ S, rho a z = 1 - r → u z ≤ v z) :
    ∀ z ∈ closure (holes S r), ‖z‖ ≤ s → u z ≤ v z := by
  intro z hz hzs
  rcases hzs.eq_or_lt with h | h
  · exact hcirc z hz h
  have hopen := isOpen_holes hSD hr0
  have hsub : closure (holes S r ∩ ball 0 s) ⊆ closure (holes S r) :=
    closure_mono inter_subset_left
  refine le_of_le_frontier (hopen.inter isOpen_ball)
    (isBounded_ball.subset inter_subset_right) (hu.mono inter_subset_left) (huc.mono hsub)
    (hv.mono inter_subset_left) (hvc.mono hsub) (fun w hw ↦ ?_) z ?_
  · have hwc := hsub (frontier_subset_closure hw)
    rcases frontier_inter_subset _ _ hw with ⟨hwf, hwb⟩ | ⟨_, hwf⟩
    · rw [closure_ball _ hs0.ne', mem_closedBall_zero_iff] at hwb
      rcases mem_frontier_holes hSD hr0 hwf with h1 | ⟨_, a, ha, h'⟩
      · linarith
      · exact hbub w hwc hwb a ha h'
    · rw [frontier_ball _ hs0.ne', mem_sphere_zero_iff_norm] at hwf
      exact hcirc w hwc hwf
  · rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 h, hz⟩

/-! ## The facts (F1)–(F3) -/

/-- (F1): in the closure of the domain `G_a ≤ a_r = log (1 / (1 - r))`. -/
theorem green_le_of_mem_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr1 : r < 1) (ha : a ∈ S)
    (hz : z ∈ closure (holes S r)) : green a z ≤ -Real.log (1 - r) :=
  neg_le_neg (Real.log_le_log (by linarith)
    (le_rho_of_mem_closure (r := fun _ ↦ 1 - r) hSD ha hz))

/-- On the boundary of the bubble of `a`, `G_a = log (1 / (1 - r))`. -/
theorem green_eq_of_rho_eq (h : rho a z = 1 - r) : green a z = -Real.log (1 - r) := by
  rw [green, h]

/-- (F2): at most one point of a separated sequence is within `δ₀ ≤ δ/2` of `z`. -/
theorem eq_of_rho_lt (hΛ : SepBy δ Λ) (hδ₀ : δ₀ ≤ δ / 2) (ha : a ∈ Λ) (hb : b ∈ Λ)
    (hz : z ∈ 𝔻) (haz : rho a z < δ₀) (hbz : rho b z < δ₀) : a = b := by
  by_contra hab
  have h1 := hΛ.separated a ha b hb hab
  have h2 := rho_le_add (hΛ.subset ha) (hΛ.subset hb) hz
  rw [rho_comm z b] at h2
  linarith

/-- (F3): if `ρ(a, z) ≤ 1/3` then `1 - |a|` and `1 - |z|` are comparable. -/
theorem one_sub_norm_of_rho_le (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : rho a z ≤ 1 / 3) :
    (1 - ‖z‖) / 2 ≤ 1 - ‖a‖ ∧ 1 - ‖a‖ ≤ 2 * (1 - ‖z‖) := by
  have h1 := one_sub_norm_mul_le hz ha (rho_comm a z ▸ h)
  have h2 := one_sub_norm_mul_le ha hz h
  norm_num at h1 h2
  constructor <;> linarith

/-- (F3), strict form: if `ρ(a, z) ≤ 1/4` then `1 - |a| < 2 (1 - |z|)` and conversely. -/
theorem one_sub_norm_of_rho_le_quarter (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) (h : rho a z ≤ 1 / 4) :
    1 - ‖z‖ < 2 * (1 - ‖a‖) ∧ 1 - ‖a‖ < 2 * (1 - ‖z‖) := by
  have h1 := one_sub_norm_mul_le hz ha (rho_comm a z ▸ h)
  have h2 := one_sub_norm_mul_le ha hz h
  have hz1 := mem_ball_zero_iff.1 hz
  have ha1 := mem_ball_zero_iff.1 ha
  norm_num at h1 h2
  constructor <;> linarith

/-! ## Sums of Green functions -/

/-- A sum of Green functions is nonnegative in the closed disk. -/
theorem sum_green_nonneg (hF : ∀ a ∈ F, a ∈ 𝔻) (hz : ‖z‖ ≤ 1) : 0 ≤ ∑ a ∈ F, green a z :=
  Finset.sum_nonneg fun a ha ↦ green_nonneg (hF a ha) (mem_closedBall_zero_iff.2 hz)

/-- A sum of Green functions vanishes on the unit circle. -/
theorem sum_green_eq_zero (hF : ∀ a ∈ F, a ∈ 𝔻) (hz : ‖z‖ = 1) : ∑ a ∈ F, green a z = 0 :=
  Finset.sum_eq_zero fun a ha ↦
    green_eq_zero_of_mem_sphere (hF a ha) (mem_sphere_zero_iff_norm.2 hz)

/-- A finite linear combination of harmonic functions is harmonic. -/
theorem harmonicOnNhd_sum_mul {ι : Type*} (t : Finset ι) (c : ι → ℝ) {f : ι → ℂ → ℝ}
    {Ω : Set ℂ} (h : ∀ i ∈ t, HarmonicOnNhd (f i) Ω) :
    HarmonicOnNhd (fun z ↦ ∑ i ∈ t, c i * f i z) Ω :=
  HarmonicOnNhd.sum fun i hi ↦ (h i hi).const_smul (c := c i)

/-- `z ↦ p - q f z` is harmonic if `f` is. -/
theorem harmonicOnNhd_const_sub_mul {f : ℂ → ℝ} {Ω : Set ℂ} (p q : ℝ)
    (h : HarmonicOnNhd f Ω) : HarmonicOnNhd (fun z ↦ p - q * f z) Ω :=
  (harmonicOnNhd_const p).sub (h.const_smul (c := q))

/-- A sum of Green functions of centres of bubbles is harmonic in the domain. -/
theorem harmonicOnNhd_sum_green_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr1 : r < 1) (hF : F ⊆ S) :
    HarmonicOnNhd (fun z ↦ ∑ a ∈ F, green a z) (holes S r) :=
  harmonicOnNhd_sum_green (fun _ ha ↦ hSD (hF ha)) sdiff_subset fun _ ha h ↦
    (champagne_subset_sdiff (r := fun _ ↦ 1 - r) (Finset.mem_coe.2 (hF ha)) (sub_pos.2 hr1) h).2 rfl

/-- A sum of Green functions of centres of bubbles is continuous on the closure of the domain. -/
theorem continuousOn_sum_green_holes (hSD : (S : Set ℂ) ⊆ 𝔻) (hr1 : r < 1) (hF : F ⊆ S) :
    ContinuousOn (fun z ↦ ∑ a ∈ F, green a z) (closure (holes S r)) :=
  continuousOn_sum_green (fun _ ha ↦ hSD (hF ha)) (closure_champagne_subset _ _) fun _ ha h ↦
    (closure_champagne_subset_sdiff (r := fun _ ↦ 1 - r) hSD (Finset.mem_coe.2 (hF ha))
      (sub_pos.2 hr1) h).2 rfl

/-- The upper estimate of `exists_sum_green_le` for a fixed set `Λ`: at the points `z` of the disk,
the points `a` with `|a| ≤ s` and `ρ(a, z) ≥ δ₀` contribute at most
`β log⁺ ((1 - |z|) / (1 - s)) + K`. -/
def DiskSumLE (Λ : Set ℂ) (β δ₀ K : ℝ) : Prop :=
  ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ 𝔻, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
    ∑ a ∈ F, green a z ≤ β * max 0 (Real.log ((1 - ‖z‖) / (1 - s))) + K

/-- The upper estimate of `exists_sum_green_annulus_le` for a fixed set `Λ`: the points `a` with
`s' < |a| ≤ s` and `ρ(a, z) ≥ δ₀` contribute at most `β log ((1 - s') / (1 - s)) + K`. -/
def AnnulusSumLE (Λ : Set ℂ) (β δ₀ K : ℝ) : Prop :=
  ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s < 1 → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
    (∀ a ∈ F, a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
    ∑ a ∈ F, green a z ≤ β * Real.log ((1 - s') / (1 - s)) + K

/-- The lower estimate of `exists_le_sum_green_annulus` for a fixed set `Λ`: for `|z| ≤ s'` the
points `a` with `s' < |a| ≤ s` contribute at least `α log ((1 - s') / (1 - s)) - K`. -/
def LEAnnulusSum (Λ : Set ℂ) (α K : ℝ) : Prop :=
  ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s → s < 1 → ∀ F : Finset ℂ,
    (∀ a, a ∈ F ↔ a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s) → ∀ z : ℂ, ‖z‖ ≤ s' →
    α * Real.log ((1 - s') / (1 - s)) - K ≤ ∑ a ∈ F, green a z

/-- By (F1) and (F2), the points near `z` contribute at most `log (1 / (1 - r))` to a sum. -/
theorem sum_green_le_add (hΛ : SepBy δ Λ) (hδ₀ : δ₀ ≤ δ / 2) (hSΛ : ∀ a ∈ S, a ∈ Λ)
    (hF : F ⊆ S) (hr0 : 0 < r) (hr1 : r < 1) (hz : z ∈ closure (holes S r)) (hz1 : ‖z‖ < 1) :
    ∑ a ∈ F, green a z ≤
      -Real.log (1 - r) + ∑ a ∈ F with δ₀ ≤ rho a z, green a z := by
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun a ↦ δ₀ ≤ rho a z), add_comm]
  refine add_le_add ?_ le_rfl
  have hA : 0 ≤ -Real.log (1 - r) :=
    neg_nonneg.2 (Real.log_nonpos (by linarith) (by linarith))
  have hcard : (F.filter fun a ↦ ¬δ₀ ≤ rho a z).card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
    rw [Finset.mem_filter, not_le] at ha hb
    exact eq_of_rho_lt hΛ hδ₀ (hSΛ a (hF ha.1)) (hSΛ b (hF hb.1))
      (mem_ball_zero_iff.2 hz1) ha.2 hb.2
  refine (Finset.sum_le_card_nsmul _ _ _ fun a ha ↦
    green_le_of_mem_holes hSD hr1 (hF (Finset.mem_filter.1 ha).1) hz).trans ?_
  calc _ ≤ 1 • -Real.log (1 - r) := nsmul_le_nsmul_left hA hcard
    _ = _ := one_nsmul _

/-- The lower estimate between two circles: if `|z| ≤ s_j^+`, the points with
`s_j < |a| ≤ s_{j+1}^-` contribute at least `α x - C` at `z`. The constant `C` is the one of
`exists_le_sum_green_annulus` plus `2 α log 2`. -/
theorem le_sum_green_level {K : ℝ} (hK : LEAnnulusSum Λ α K)
    (hΛ : SepBy δ Λ) (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r)
    (hx : 3 * Real.log 2 ≤ x) {j : ℕ} (hj : 1 - r ≤ Real.exp (-(((j + 1 : ℕ) : ℝ) * x)))
    (hF : F ⊆ S)
    (hFS : ∀ a ∈ S, level x j < ‖a‖ → ‖a‖ ≤ 1 - 2 * Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) → a ∈ F)
    (hz : ‖z‖ ≤ 1 - Real.exp (-(j * x)) / 2) :
    α * x - (2 * α * Real.log 2 + K) ≤ ∑ a ∈ F, green a z := by
  have hx0 : 0 ≤ x := by linarith [Real.log_pos one_lt_two]
  set e := Real.exp (-(j * x)) with he
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) with he'
  have he'0 : 0 < e' := Real.exp_pos _
  have he1 : e ≤ 1 := exp_level_le_one hx0 j
  have hee : e' ≤ e / 8 := exp_level_succ_le hx j
  set s' := max (1 - e / 2) (1 / 2)
  have hs'' : s' = 1 - e / 2 := max_eq_left (by linarith)
  have hle : s' ≤ 1 - 2 * e' := by rw [hs'']; linarith
  have h0 : 0 ≤ s' := le_trans (by norm_num) (le_max_right _ _)
  have ht1 : 1 - 2 * e' < 1 := by linarith
  set G := S.filter fun a ↦ s' < ‖a‖ ∧ ‖a‖ ≤ 1 - 2 * e' with hGdef
  have hG : ∀ a, a ∈ G ↔ a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ 1 - 2 * e' := fun a ↦ by
    rw [hGdef, Finset.mem_filter, hS]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, (le_max_right _ _).trans_lt h.2.1, ?_⟩, h.2⟩⟩
    linarith [h.2.2]
  have hGF : G ⊆ F := fun a ha ↦ by
    obtain ⟨haΛ, ha1, ha2⟩ := (hG a).1 ha
    refine hFS a ((hS a).2 ⟨haΛ, (le_max_right _ _).trans_lt ha1, by linarith⟩) ?_ ha2
    have : 1 - e / 2 < ‖a‖ := (le_max_left _ _).trans_lt ha1
    rw [level, ← he]
    linarith
  have h1 := hK s' (1 - 2 * e') h0 hle ht1 G hG z (hz.trans (le_max_left _ _))
  have hlog : Real.log ((1 - s') / (1 - (1 - 2 * e'))) = x - 2 * Real.log 2 := by
    have h2 : (1 - s') / (1 - (1 - 2 * e')) = (1 * e) / (4 * e') := by
      rw [hs'']
      field_simp
      ring
    rw [h2, he, he', log_exp_ratio one_pos (by norm_num : (0 : ℝ) < 4), one_div, Real.log_inv,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hlog] at h1
  have h3 : ∑ a ∈ G, green a z ≤ ∑ a ∈ F, green a z := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hGF fun a ha _ ↦ ?_
    refine green_nonneg (hΛ.subset ((hS a).1 (hF ha)).1) (mem_closedBall_zero_iff.2 ?_)
    linarith
  linarith

end HMD

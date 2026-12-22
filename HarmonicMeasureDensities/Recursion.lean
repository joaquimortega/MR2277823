/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Annuli

/-!
# Estimates that hold for every centre (first and third parts of the proof of Theorem 3.1)

The disk `|z| ≤ r` is cut into `n` annuli by the circles `|z| = 1 - (1 - r)^{j/n}`, with `n`
**fixed** while `r → 1`. The harmonic measure of the exterior boundary is estimated from each circle
to the next one by means of finite sums of Green functions.

## Implementation notes

* Both parts are an induction on the number of circles, from the last one, `|z| = r`, to the
  origin. One step is `le_on_level_of_succ` in the first part and `ge_on_level_of_succ` in the
  third.
* In the first part the comparison function is `M (1 + K / D) - (M / D) ∑ G_a`, where the sum is
  over the centres of one annulus, except those very near its outer circle.
* In the third part the bound on each circle contains the sum of `G_a(z)` over the centres within
  `δ₀` of `z`, because the circle may pass near a bubble. At the origin that sum is empty.
* The number `n` of annuli is chosen in `exists_nat_le_mul_div` and `exists_nat_exp_le_pow`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {S : Finset ℂ} {r x α β δ δ₀ C₀ C₁ ε : ℝ} {u : ℂ → ℝ}

/-! ## The first part: the step from one circle to the next -/

/-- The first part: on the circle `|z| = s_{j+1}` the points with `s_j < |a| ≤ s_{j+1}^-` are
far, so their sum is bounded. -/
private theorem sum_green_le_on_outer_circle {j : ℕ} {β K₁ : ℝ} {z : ℂ} {F : Finset ℂ}
    (hΛ : SepBy δ Λ) (hδ₀' : δ₀ ≤ 1 / 3)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hx : 3 * Real.log 2 ≤ x) (hz : ‖z‖ = level x (j + 1))
    (hF : ∀ a ∈ F, a ∈ Λ ∧ ‖a‖ ≤ 1 - 2 * Real.exp (-(((j + 1 : ℕ) : ℝ) * x))) :
    ∑ a ∈ F, green a z ≤ K₁ := by
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x))
  have he'0 : 0 < e' := Real.exp_pos _
  have he'8 : e' ≤ 1 / 8 := exp_level_succ_le_eighth hx j
  have hze : ‖z‖ = 1 - e' := hz
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
  refine (hK₁ (1 - 2 * e') ⟨by linarith, by linarith⟩ z hz1 F fun a ha ↦ ?_).trans ?_
  · obtain ⟨haΛ, ha2⟩ := hF a ha
    refine ⟨haΛ, ha2, hδ₀'.trans ?_⟩
    rw [rho_comm]
    exact one_third_le_rho hz1 (hΛ.subset haΛ) (by linarith)
  · have h1 : (1 - ‖z‖) / (1 - (1 - 2 * e')) = 1 / 2 := by
      rw [hze]
      field_simp
      ring
    rw [h1, max_eq_left (Real.log_nonpos (by norm_num) (by norm_num))]
    linarith

/-- One step of the first part: a bound `M` on the circle `|z| = s_{j+1}` gives the bound
`M (1 - θ)` on the circle `|z| = s_j`. -/
private theorem le_on_level_of_succ {n j : ℕ} {β K K₁ K₂ K₃ M : ℝ}
    (hΛ : SepBy δ Λ)
    (hδ₀ : δ₀ ≤ δ / 2) (hδ₀' : δ₀ ≤ 1 / 3)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hK₂ : AnnulusSumLE Λ β δ₀ K₂)
    (hK₃ : LEAnnulusSum Λ α K₃)
    (hβ : 0 ≤ β) (hK : K₁ ≤ K) (hK' : 2 * α * Real.log 2 + K₃ ≤ K) (hK0 : 0 ≤ K) (hK₂0 : 0 ≤ K₂)
    (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) (hx : 3 * Real.log 2 ≤ x)
    (hr0 : 0 < r) (hr : 1 - r = Real.exp (-(n * x))) (hj : j + 1 ≤ n)
    (hu : HarmonicOnNhd u (holes S r)) (huc : ContinuousOn u (closure (holes S r)))
    (hbub : ∀ z ∈ closure (holes S r), ∀ a ∈ S, rho a z = 1 - r → u z = 0) (hM : 0 ≤ M)
    (hcirc : ∀ z ∈ closure (holes S r), ‖z‖ = level x (j + 1) → u z ≤ M) :
    ∀ z ∈ closure (holes S r), ‖z‖ = level x j →
      u z ≤ M * max 0 (1 - (α * x - 2 * K) / (n * x + (β * x + K₂))) := by
  intro z₀ hz₀ hz₀s
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  set e := Real.exp (-(j * x)) with he
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) with he'
  have he'0 : 0 < e' := Real.exp_pos _
  have he1 : e ≤ 1 := exp_level_le_one hx0.le j
  have hee : e' ≤ e / 8 := exp_level_succ_le hx j
  have hr1 : r < 1 := by linarith [Real.exp_pos (-(n * x))]
  have hA : -Real.log (1 - r) = n * x := by rw [hr, Real.log_exp, neg_neg]
  have hSΛ : ∀ a ∈ S, a ∈ Λ := fun a ha ↦ ((hS a).1 ha).1
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  set F := S.filter fun a ↦ level x j < ‖a‖ ∧ ‖a‖ ≤ 1 - 2 * e' with hF
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hFmem : ∀ a ∈ F, a ∈ Λ ∧ level x j < ‖a‖ ∧ ‖a‖ ≤ 1 - 2 * e' := fun a ha ↦ by
    rw [hF, Finset.mem_filter] at ha
    exact ⟨hSΛ a ha.1, ha.2⟩
  set U : ℂ → ℝ := fun z ↦ ∑ a ∈ F, green a z
  set D := n * x + (β * x + K₂) with hD
  have hD0 : 0 < D := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_succ j.zero_le).trans hj
    have : 0 < (n : ℝ) * x := mul_pos (by linarith) hx0
    have : 0 ≤ β * x := mul_nonneg hβ hx0.le
    linarith
  have hw : ∀ z, M * (1 + K / D) - M / D * U z = M * (1 - (U z - K) / D) := fun z ↦ by ring
  have hlevel : level x (j + 1) = 1 - e' := rfl
  have hcmp := le_on_holes_level (s := level x (j + 1)) (u := u)
    (v := fun z ↦ M * (1 + K / D) - M / D * U z) hSD hr0 (by linarith) (by linarith) hu huc
    (harmonicOnNhd_const_sub_mul _ _ (harmonicOnNhd_sum_green_holes hSD hr1 hFS))
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_sum_green_holes hSD hr1 hFS)))
    (fun z hz hzs ↦ ?_) (fun z hz hzs a ha haz ↦ ?_) z₀ hz₀
    (by rw [hz₀s]; exact level_mono hx0.le j.le_succ)
  · refine hcmp.trans ?_
    rw [hw]
    refine mul_le_mul_of_nonneg_left (le_max_of_le_right ?_) hM
    have hlow : α * x - (2 * α * Real.log 2 + K₃) ≤ U z₀ := by
      refine le_sum_green_level hK₃ hΛ hS hx (j := j) ?_ hFS (fun a ha h1 h2 ↦ ?_) ?_
      · rw [hr]
        exact exp_level_anti hx0.le hj
      · exact Finset.mem_filter.2 ⟨ha, h1, h2⟩
      · rw [hz₀s, level]
        linarith [Real.exp_pos (-(j * x))]
    refine sub_le_sub_left (div_le_div_of_nonneg_right ?_ hD0.le) 1
    linarith
  · have hUz : U z ≤ K := (sum_green_le_on_outer_circle hΛ hδ₀' hK₁ hx hzs
      fun a ha ↦ ⟨(hFmem a ha).1, (hFmem a ha).2.2⟩).trans hK
    refine (hcirc z hz hzs).trans ?_
    rw [hw]
    exact le_mul_of_one_le_right hM
      (by linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hUz) hD0.le])
  · have hz1 : ‖z‖ < 1 := by linarith
    have hUz : U z ≤ D := by
      refine (sum_green_le_add hΛ hδ₀ hSΛ hFS hr0 hr1 hz hz1).trans ?_
      rw [hA, hD]
      refine add_le_add le_rfl ?_
      refine (hK₂ (level x j) (1 - 2 * e') (by rw [level, ← he]; linarith)
        (by rw [level, ← he]; linarith) (by linarith) z (mem_ball_zero_iff.2 hz1) _
        fun a ha ↦ ?_).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hβ) le_rfl)
      · rw [Finset.mem_filter] at ha
        obtain ⟨haΛ, ha1, ha2⟩ := hFmem a ha.1
        exact ⟨haΛ, ha1, ha2, ha.2⟩
      · have h1 : (1 - level x j) / (1 - (1 - 2 * e')) = (1 * e) / (2 * e') := by
          rw [level, ← he]
          ring
        rw [h1, he, he', log_exp_ratio one_pos two_pos, one_div, Real.log_inv]
        push_cast
        linarith [Real.log_pos one_lt_two]
    rw [hbub z hz a ha haz, hw]
    exact mul_nonneg hM
      (sub_nonneg.2 ((div_le_one hD0).2 (by linarith)))

/-- The choice of the number `n` of annuli in the first part. -/
private theorem exists_nat_le_mul_div {K K₂ : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (hεα : ε < α)
    (hK₂ : 0 ≤ K₂) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ A₀ : ℝ, ∀ A, A₀ ≤ A → 3 * Real.log 2 ≤ A / n ∧
      α - ε ≤ n * ((α * (A / n) - 2 * K) / (A + (β * (A / n) + K₂))) := by
  have : 0 < α := hε.trans hεα
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 * α * β / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnβ : 2 * α * β < n * ε := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn)
  refine ⟨n, by exact_mod_cast hn1.le, max (3 * Real.log 2 * n)
    (max 1 ((2 * n * K + (α - ε) * K₂) * 2 / ε)), fun A hA ↦ ?_⟩
  have hA1 : 3 * Real.log 2 * n ≤ A := (le_max_left _ _).trans hA
  have hA2 : 1 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hA3 : (2 * n * K + (α - ε) * K₂) * 2 ≤ A * ε :=
    (div_le_iff₀ hε).1 ((le_max_right _ _).trans ((le_max_right _ _).trans hA))
  refine ⟨(le_div_iff₀ hn0).2 hA1, ?_⟩
  set y := A / n with hy
  have hAy : A = n * y := by
    rw [hy]
    field_simp
  have hy0 : 0 < y := div_pos (by linarith) hn0
  have hD : 0 < A + (β * y + K₂) := by
    have := mul_nonneg hβ hy0.le
    linarith
  rw [← mul_div_assoc, le_div_iff₀ hD]
  have h1 : (α - ε) * (β * y) ≤ A * ε / 2 := by
    have h2 : (α - ε) * (β * y) ≤ α * (β * y) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hβ hy0.le)
    have h3 := mul_le_mul_of_nonneg_right hnβ.le hy0.le
    rw [hAy]
    linarith
  have h4 : (n : ℝ) * (α * y - 2 * K) = α * A - 2 * n * K := by
    rw [hAy]
    ring
  rw [h4]
  linarith

/-- First part (`D⁻ ≤ D_h⁻`): `ω(0, ∂𝔻, Ω(Λ; 0, r)) ≤ e^{-(α - ε)}`, uniformly in `Λ`. -/
theorem exists_harmonicMeasure_le (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(α - ε)) := by
  rcases le_or_gt α ε with hαε | hεα
  · refine ⟨3 / 4, by norm_num, fun r _ Λ _ _ ↦ ?_⟩
    exact (measureReal_harmonicMeasure_le_one _ _ _).trans (Real.one_le_exp (by linarith))
  obtain ⟨β, hβ, hUp⟩ := exists_upperSum_of_sepBy hδ hδ1
  have hδ₀ : 0 < min (δ / 2) (1 / 3) := lt_min (by linarith) (by norm_num)
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_sum_green_le (β := β) hδ hδ1 hδ₀ hβ
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_sum_green_annulus_le hδ hδ1 hδ₀ hβ hβ
  obtain ⟨K₃, hK₃0, hK₃⟩ := exists_le_sum_green_annulus hδ hδ1 hα hC₀
  set K := K₁ + (2 * α * Real.log 2 + K₃)
  have hlog : 0 ≤ 2 * α * Real.log 2 :=
    mul_nonneg (by linarith) (Real.log_pos one_lt_two).le
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨n, hn, A₀, hA₀⟩ := exists_nat_le_mul_div hβ hε hεα hK₂0 (K := K)
  obtain ⟨r₀, hr₀, hr₀A⟩ := exists_radius_of_le_log A₀
  refine ⟨r₀, hr₀, fun r hr Λ hΛ hL ↦ ?_⟩
  have hr12 : 1 / 2 < r := hr₀.1.trans hr.1
  have hr0 : 0 < r := by linarith
  obtain ⟨hx, hθ⟩ := hA₀ _ (hr₀A r hr)
  set x := Real.log (1 / (1 - r)) / n
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hnx : (n : ℝ) * x = Real.log (1 / (1 - r)) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))
  have hrx : 1 - r = Real.exp (-(n * x)) := one_sub_eq_exp hn hr.2
  rw [← hnx] at hθ
  obtain ⟨S, hS⟩ := exists_centres hδ hΛ hr.2
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset ((hS a).1 ha).1
  rw [localChampagne_zero_eq hS]
  obtain ⟨u, hu, huc, h01, -, hbub, hω⟩ := exists_holes_solution hSD hr0 hr.2
  have h0 := zero_mem_holes (fun a ha ↦ ((hS a).1 ha).2.1) hr12
  rw [hω 0 h0]
  set θ := (α * x - 2 * K) / (n * x + (β * x + K₂))
  have hind : ∀ k ≤ n, ∀ z ∈ closure (holes S r), ‖z‖ = level x (n - k) →
      u z ≤ max 0 (1 - θ) ^ k := by
    intro k
    induction k with
    | zero => exact fun _ z hz _ ↦ by simpa using (h01 z hz).2
    | succ k ih =>
      intro hk z hz hzs
      have hkn : n - (k + 1) + 1 = n - k := by omega
      rw [pow_succ]
      refine le_on_level_of_succ (j := n - (k + 1)) (K := K) (M := max 0 (1 - θ) ^ k) hΛ
        (min_le_left _ _) (min_le_right _ _) (hK₁ Λ hΛ (hUp Λ hΛ)) (hK₂ Λ hΛ (hUp Λ hΛ))
        (hK₃ Λ hΛ hL) hβ (by linarith)
        (by linarith) hK0 hK₂0 hS hx hr0 hrx (by omega) hu huc hbub
        (pow_nonneg (le_max_left _ _) _) (fun w hw hws ↦ ?_) z hz hzs
      rw [hkn] at hws
      exact ih (by omega) w hw hws
  have h := hind n le_rfl 0 (subset_closure h0) (by simp)
  refine h.trans ?_
  have hmax : max 0 (1 - θ) ≤ Real.exp (-θ) :=
    max_le (Real.exp_pos _).le (by linarith [Real.add_one_le_exp (-θ)])
  refine (pow_le_pow_left₀ (le_max_left _ _) hmax n).trans ?_
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.2 (by linarith)

/-! ## The third part -/

/-- The third part, start of the induction, on the last circle `|z| = r`. -/
private theorem le_on_last_circle {β K₁ : ℝ}
    (hΛ : SepBy δ Λ)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) (hr0 : 0 < r) (hr1 : r < 1)
    (hu : HarmonicOnNhd u (holes S r)) (huc : ContinuousOn u (closure (holes S r)))
    (hcirc : ∀ z ∈ closure (holes S r), ‖z‖ = 1 → u z = 1)
    (hbub : ∀ z ∈ closure (holes S r), ∀ a ∈ S, rho a z = 1 - r → u z = 0)
    {A κ : ℝ} (hA : -Real.log (1 - r) = A) (hA0 : 0 < A) (hK : K₁ / A ≤ κ) (hκ : κ < 1) :
    ∀ z ∈ closure (holes S r), ‖z‖ = r →
      (1 - κ) * (1 - (∑ a ∈ S with rho a z < δ₀, green a z) / (A * (1 - κ))) ≤ u z := by
  intro z hz hzr
  have hSΛ : ∀ a ∈ S, a ∈ Λ := fun a ha ↦ ((hS a).1 ha).1
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
  have hall : ∀ w ∈ closure (holes S r), 1 - A⁻¹ * ∑ a ∈ S, green a w ≤ u w := by
    refine le_on_holes hSD hr0 (harmonicOnNhd_const_sub_mul _ _
      (harmonicOnNhd_sum_green_holes hSD hr1 subset_rfl))
      (continuousOn_const.sub (continuousOn_const.mul
        (continuousOn_sum_green_holes hSD hr1 subset_rfl))) hu huc (fun w hw h ↦ ?_)
      (fun w hw h a ha haw ↦ ?_)
    · rw [sum_green_eq_zero (fun a ha ↦ hSD ha) h, hcirc w hw h, mul_zero, sub_zero]
    · rw [hbub w hw a ha haw, sub_nonpos, inv_mul_eq_div, one_le_div₀ hA0]
      refine hA.symm.le.trans ((green_eq_of_rho_eq haw).symm.le.trans ?_)
      exact Finset.single_le_sum (f := fun b ↦ green b w)
        (fun b hb ↦ green_nonneg (hSD hb) (mem_closedBall_zero_iff.2 h.le)) ha
  have hfar : ∑ a ∈ S with ¬rho a z < δ₀, green a z ≤ K₁ := by
    refine (hK₁ r ⟨hr0.le, hr1⟩ z hz1 _ fun a ha ↦ ?_).trans ?_
    · rw [Finset.mem_filter, not_lt] at ha
      exact ⟨hSΛ a ha.1, ((hS a).1 ha.1).2.2.le, ha.2⟩
    · rw [hzr, div_self (by linarith : 1 - r ≠ 0), Real.log_one, max_self, mul_zero, zero_add]
  refine le_trans ?_ (hall z hz)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun a ↦ rho a z < δ₀)]
  set g := ∑ a ∈ S with rho a z < δ₀, green a z
  have h1 : (1 - κ) * (1 - g / (A * (1 - κ))) = 1 - κ - g / A := by
    have : 1 - κ ≠ 0 := by linarith
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hfar (inv_nonneg.2 hA0.le)
  rw [inv_mul_eq_div A K₁] at h2
  rw [h1, mul_add, inv_mul_eq_div A g]
  linarith

/-- The third part, the step from the circle `|z| = s_{j+1}` to the circle `|z| = s_j`: the
function `V = ∑ c_a G_a` that is compared with `u`, evaluated on `|z| = s_j`. -/
private theorem weighted_sum_le {j : ℕ} {β K₁ K₂ A κ : ℝ} {z : ℂ}
    (hΛ : SepBy δ Λ) (hδ₀ : δ₀ ≤ 1 / 4)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hK₂ : AnnulusSumLE Λ β δ₀ K₂)
    (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) (hx : 3 * Real.log 2 ≤ x)
    (hz : ‖z‖ = level x j) (hA0 : 0 < A) (hκ : κ ≤ 1 / 2)
    (hκA : β * x + (β * (Real.log 2 + Real.log 4) + K₁ + K₂) ≤ κ * A) :
    A⁻¹ * ∑ a ∈ S with ‖a‖ ≤ 1 - Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) / 2, green a z +
      ((A * (1 - κ))⁻¹ - A⁻¹) *
        ∑ a ∈ S with ‖a‖ ≤ 1 - Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) / 2 ∧
          1 - 2 * Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) < ‖a‖, green a z ≤
      κ + (∑ a ∈ S with rho a z < δ₀, green a z) / A := by
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  set e := Real.exp (-(j * x)) with he
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) with he'
  have he'0 : 0 < e' := Real.exp_pos _
  have he1 : e ≤ 1 := exp_level_le_one hx0.le j
  have hee : e' ≤ e / 8 := exp_level_succ_le hx j
  have hze : ‖z‖ = 1 - e := hz
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
  have hSΛ : ∀ a ∈ S, a ∈ Λ := fun a ha ↦ ((hS a).1 ha).1
  have hSD : ∀ a ∈ S, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  have hG : ∀ a ∈ S, 0 ≤ green a z := fun a ha ↦
    green_nonneg (hSD a ha) (ball_subset_closedBall hz1)
  set F := S.filter fun a ↦ ‖a‖ ≤ 1 - e' / 2 with hF
  set N := S.filter fun a ↦ ‖a‖ ≤ 1 - e' / 2 ∧ 1 - 2 * e' < ‖a‖ with hN
  set g := ∑ a ∈ S with rho a z < δ₀, green a z
  have hFle : ∑ a ∈ F, green a z ≤ g + (β * (x + Real.log 2) + K₁) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun a ↦ rho a z < δ₀)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      fun a ha _ ↦ hG a (Finset.mem_filter.1 ha).1) ?_
    refine (hK₁ (1 - e' / 2) ⟨by linarith, by linarith⟩ z hz1 _ fun a ha ↦ ?_).trans ?_
    · rw [Finset.mem_filter, hF, Finset.mem_filter, not_lt] at ha
      exact ⟨hSΛ a ha.1.1, ha.1.2, ha.2⟩
    · have h1 : (1 - ‖z‖) / (1 - (1 - e' / 2)) = (1 * e) / (1 / 2 * e') := by
        rw [hze]
        ring
      have h2 : Real.log ((1 - ‖z‖) / (1 - (1 - e' / 2))) = x + Real.log 2 := by
        rw [h1, he, he', log_exp_ratio one_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div_one_div]
        push_cast
        ring
      rw [h2, max_eq_right (add_nonneg hx0.le (Real.log_pos one_lt_two).le)]
  have hNle : ∑ a ∈ N, green a z ≤ β * Real.log 4 + K₂ := by
    refine (hK₂ (1 - 2 * e') (1 - e' / 2) (by linarith) (by linarith) (by linarith)
      z hz1 N fun a ha ↦ ?_).trans_eq ?_
    · rw [hN, Finset.mem_filter] at ha
      refine ⟨hSΛ a ha.1, ha.2.2, ha.2.1, le_of_not_gt fun h ↦ ?_⟩
      have := (one_sub_norm_of_rho_le_quarter (hSD a ha.1) hz1 (h.le.trans hδ₀)).1
      linarith [ha.2.2]
    · have h1 : (1 - (1 - 2 * e')) / (1 - (1 - e' / 2)) = 4 := by
        rw [show 1 - (1 - 2 * e') = 4 * (1 - (1 - e' / 2)) by ring]
        exact mul_div_cancel_right₀ 4 (by linarith : 1 - (1 - e' / 2) ≠ 0)
      rw [h1]
  have hc : (A * (1 - κ))⁻¹ - A⁻¹ ≤ A⁻¹ := by
    have h1 : (A * (1 - κ))⁻¹ ≤ (A / 2)⁻¹ := by
      refine inv_anti₀ (half_pos hA0) ?_
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) hA0.le
    rw [inv_div, div_eq_mul_inv] at h1
    linarith
  have hN0 : 0 ≤ ∑ a ∈ N, green a z :=
    Finset.sum_nonneg fun a ha ↦ hG a (Finset.mem_filter.1 ha).1
  refine (add_le_add (mul_le_mul_of_nonneg_left hFle (inv_nonneg.2 hA0.le))
    (mul_le_mul hc hNle hN0 (inv_nonneg.2 hA0.le))).trans ?_
  rw [← mul_add, inv_mul_eq_div, div_le_iff₀ hA0, add_mul, div_mul_cancel₀ _ hA0.ne']
  linarith

/-- The third part: `V ≥ 1` on the boundaries of the bubbles that meet `|z| ≤ s_{j+1}`. -/
private theorem one_le_weighted_sum {n j : ℕ} {A : ℝ} {a z : ℂ} {F : Finset ℂ} {c : ℂ → ℝ}
    (hSD : (S : Set ℂ) ⊆ 𝔻) (hx : 3 * Real.log 2 ≤ x) (hr : 1 - r = Real.exp (-(n * x)))
    (hn : j + 1 ≤ n) (hA : -Real.log (1 - r) = A) (hA0 : 0 < A) (hcA : ∀ b, A⁻¹ ≤ c b)
    (hF : F = S.filter fun b ↦ ‖b‖ ≤ 1 - Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) / 2)
    (hz : ‖z‖ ≤ level x (j + 1)) (ha : a ∈ S) (haz : rho a z = 1 - r) :
    1 ≤ ∑ b ∈ F, c b * green b z := by
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x))
  have he'0 : 0 < e' := Real.exp_pos _
  have he'8 : e' ≤ 1 / 8 := exp_level_succ_le_eighth hx j
  have hre : 1 - r ≤ e' := hr ▸ exp_level_anti hx0.le hn
  have hze : ‖z‖ ≤ 1 - e' := hz
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
  have haF : a ∈ F := by
    have := (one_sub_norm_of_rho_le (hSD ha) hz1 (by rw [haz]; linarith)).1
    rw [hF]
    exact Finset.mem_filter.2 ⟨ha, by linarith⟩
  have hG : ∀ b ∈ F, 0 ≤ c b * green b z := fun b hb ↦
    mul_nonneg ((inv_nonneg.2 hA0.le).trans (hcA b))
      (green_nonneg (hSD (Finset.mem_filter.1 (hF ▸ hb)).1) (ball_subset_closedBall hz1))
  refine le_trans ?_ (Finset.single_le_sum (f := fun b ↦ c b * green b z) hG haF)
  rw [green_eq_of_rho_eq haz, hA]
  exact (inv_mul_cancel₀ hA0.ne').symm.le.trans (mul_le_mul_of_nonneg_right (hcA a) hA0.le)

/-- One step of the third part: the bound `m (1 - g / (A (1 - κ)))` on the circle
`|z| = s_{j+1}` gives the bound with `m (1 - κ)` on the circle `|z| = s_j`. -/
private theorem ge_on_level_of_succ {n j : ℕ} {β K₁ K₂ A κ m : ℝ}
    (hΛ : SepBy δ Λ) (hδ₀ : δ₀ ≤ 1 / 4)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hK₂ : AnnulusSumLE Λ β δ₀ K₂)
    (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) (hx : 3 * Real.log 2 ≤ x)
    (hr0 : 0 < r) (hr : 1 - r = Real.exp (-(n * x))) (hn : j + 1 ≤ n)
    (hu : HarmonicOnNhd u (holes S r)) (huc : ContinuousOn u (closure (holes S r)))
    (hbub : ∀ z ∈ closure (holes S r), ∀ a ∈ S, rho a z = 1 - r → u z = 0)
    (hA : -Real.log (1 - r) = A) (hA0 : 0 < A) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2)
    (hκA : β * x + (β * (Real.log 2 + Real.log 4) + K₁ + K₂) ≤ κ * A) (hm : 0 ≤ m)
    (hcirc : ∀ z ∈ closure (holes S r), ‖z‖ = level x (j + 1) →
      m * (1 - (∑ a ∈ S with rho a z < δ₀, green a z) / (A * (1 - κ))) ≤ u z) :
    ∀ z ∈ closure (holes S r), ‖z‖ = level x j →
      m * (1 - κ) * (1 - (∑ a ∈ S with rho a z < δ₀, green a z) / (A * (1 - κ))) ≤ u z := by
  intro z₀ hz₀ hz₀s
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  set e' := Real.exp (-(((j + 1 : ℕ) : ℝ) * x)) with he'
  have he'0 : 0 < e' := Real.exp_pos _
  have he'8 : e' ≤ 1 / 8 := exp_level_succ_le_eighth hx j
  have hlevel : level x (j + 1) = 1 - e' := rfl
  have hr1 : r < 1 := by linarith [Real.exp_pos (-(n * x))]
  have hSΛ : ∀ a ∈ S, a ∈ Λ := fun a ha ↦ ((hS a).1 ha).1
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  set F := S.filter fun a ↦ ‖a‖ ≤ 1 - e' / 2 with hF
  have hFS : F ⊆ S := Finset.filter_subset _ _
  have hκ1 : 0 < 1 - κ := by linarith
  set c : ℂ → ℝ := fun a ↦ if 1 - 2 * e' < ‖a‖ then (A * (1 - κ))⁻¹ else A⁻¹ with hc
  have hcA : ∀ a, A⁻¹ ≤ c a := fun a ↦ by
    rw [hc]
    dsimp only
    split_ifs
    · exact inv_anti₀ (mul_pos hA0 hκ1) (mul_le_of_le_one_right hA0.le (by linarith))
    · exact le_rfl
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ (inv_nonneg.2 hA0.le).trans (hcA a)
  set V : ℂ → ℝ := fun z ↦ ∑ a ∈ F, c a * green a z
  have hVh : HarmonicOnNhd V (holes S r) := harmonicOnNhd_sum_mul F c fun a ha ↦ by
    simpa using harmonicOnNhd_sum_green_holes hSD hr1 (Finset.singleton_subset_iff.2 (hFS ha))
  have hVc : ContinuousOn V (closure (holes S r)) :=
    continuousOn_finsetSum _ fun a ha ↦ continuousOn_const.mul <| by
      simpa using continuousOn_sum_green_holes hSD hr1 (Finset.singleton_subset_iff.2 (hFS ha))
  have hVG : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ a ∈ F, 0 ≤ c a * green a z := fun z hz a ha ↦
    mul_nonneg (hc0 a) (green_nonneg (hSD (hFS ha)) (mem_closedBall_zero_iff.2 hz))
  have hcmp := le_on_holes_level (s := level x (j + 1)) (u := fun z ↦ m - m * V z) (v := u)
    hSD hr0 (by linarith) (by linarith) (harmonicOnNhd_const_sub_mul _ _ hVh)
    (continuousOn_const.sub (continuousOn_const.mul hVc)) hu huc
    (fun z hz hzs ↦ ?_) (fun z hz hzs a ha haz ↦ ?_) z₀ hz₀
    (by rw [hz₀s]; exact level_mono hx0.le j.le_succ)
  · refine le_trans ?_ hcmp
    have hVsplit : V z₀ = A⁻¹ * ∑ a ∈ F, green a z₀ + ((A * (1 - κ))⁻¹ - A⁻¹) *
        ∑ a ∈ S with ‖a‖ ≤ 1 - e' / 2 ∧ 1 - 2 * e' < ‖a‖, green a z₀ := by
      rw [← Finset.filter_filter, ← hF, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_filter (s := F), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hc]
      dsimp only
      split_ifs <;> ring
    have hVle := weighted_sum_le hΛ hδ₀ hK₁ hK₂ hS hx hz₀s hA0 hκ hκA
    rw [← he', ← hF, ← hVsplit] at hVle
    have h1 := mul_le_mul_of_nonneg_left hVle hm
    have h2 : ∀ g : ℝ, m * (1 - κ) * (1 - g / (A * (1 - κ))) = m - m * (κ + g / A) :=
      fun g ↦ by
        have := hκ1.ne'
        field_simp
        ring
    rw [h2]
    linarith
  · refine le_trans ?_ (hcirc z hz hzs)
    have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
    have hgV : (∑ a ∈ S with rho a z < δ₀, green a z) / (A * (1 - κ)) ≤ V z := by
      have hsub : (S.filter fun a ↦ rho a z < δ₀) ⊆ F.filter fun a ↦ 1 - 2 * e' < ‖a‖ :=
        fun a ha ↦ by
          rw [Finset.mem_filter] at ha
          have := one_sub_norm_of_rho_le_quarter (hSD ha.1) hz1 (ha.2.le.trans hδ₀)
          rw [hzs, hlevel] at this
          rw [Finset.mem_filter, hF, Finset.mem_filter]
          exact ⟨⟨ha.1, by linarith⟩, by linarith⟩
      rw [div_eq_inv_mul, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun a ha ↦ le_of_eq ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (Finset.filter_subset _ _))
          fun a ha _ ↦ hVG z (mem_closedBall_zero_iff.1 (ball_subset_closedBall hz1)) a ha)
      rw [hc]
      dsimp only
      rw [ite_eq_left (Finset.mem_filter.1 (hsub ha)).2]
    have := mul_le_mul_of_nonneg_left hgV hm
    linarith
  · have hV1 : 1 ≤ V z := one_le_weighted_sum hSD hx hr hn hA hA0 hcA hF hzs ha haz
    rw [hbub z hz a ha haz]
    exact sub_nonpos.2 (le_mul_of_one_le_right hm hV1)

/-- The choice of the number `n` of annuli in the third part. -/
private theorem exists_nat_exp_le_pow {β : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ C : ℝ, 0 ≤ C → ∃ A₀ : ℝ, ∀ A, A₀ ≤ A → 0 < A ∧
      3 * Real.log 2 ≤ A / n ∧ (β * (A / n) + C) / A ≤ 1 / 2 ∧
      Real.exp (-(β + ε)) ≤ (1 - (β * (A / n) + C) / A) ^ (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt
    (max 1 (max (2 * (β + ε)) (2 * (β + ε) * (β + ε + 1) / ε)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn2 : 2 * (β + ε) < n := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hn3 : 2 * (β + ε) * (β + ε + 1) < n * ε :=
    (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  refine ⟨n, by exact_mod_cast hn1.le, fun C hC ↦
    ⟨max (3 * Real.log 2 * n) (max 1 (2 * n * C / ε)), fun A hA ↦ ?_⟩⟩
  have hA1 : 3 * Real.log 2 * n ≤ A := (le_max_left _ _).trans hA
  have hA2 : 1 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hA)
  have hA3 : 2 * n * C ≤ A * ε :=
    (div_le_iff₀ hε).1 ((le_max_right _ _).trans ((le_max_right _ _).trans hA))
  have hA0 : 0 < A := by linarith
  set k := β + ε / 2 with hk
  have hk0 : 0 < k := by linarith
  have hκ : (β * (A / n) + C) / A ≤ k / n := by
    have h1 : (β * (A / n) + C) / A = β / n + C / A := by field_simp
    have h2 : C / A ≤ ε / 2 / n := by
      rw [div_le_div_iff₀ hA0 hn0]
      linarith
    rw [h1, hk, add_div]
    exact add_le_add le_rfl h2
  have hkn : k / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    linarith
  refine ⟨hA0, (le_div_iff₀ hn0).2 hA1, hκ.trans hkn, ?_⟩
  have h1 := exp_neg_div_le_one_sub (t := k / n) (by linarith)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le
    (h1.trans (sub_le_sub_left hκ 1)) (n + 1))
  rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
  have hnk : 0 < n - k := by linarith
  have h2 : k / n / (1 - k / n) = k / (n - k) := by field_simp
  rw [h2, ← mul_div_assoc, div_le_iff₀ hnk]
  push_cast
  have h3 : k * (β + ε + 1) ≤ (β + ε) * (β + ε + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : k * (β + ε) ≤ (β + ε) * (β + ε) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [hk] at h3 h4 ⊢
  linarith

/-- Third part (`D_h⁺ ≤ D⁺`): `ω(0, ∂𝔻, Ω(Λ; 0, r)) ≥ e^{-(β + ε)}`, uniformly in `Λ`. -/
theorem exists_harmonicMeasure_ge (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hε : 0 < ε) :
    ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      Real.exp (-(β + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) := by
  have hδ₀ : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  set δ₀ := min (δ / 2) (1 / 4)
  have hδ₀' : δ₀ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_sum_green_le (β := β) hδ hδ1 hδ₀ hC₀
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_sum_green_annulus_le hδ hδ1 hδ₀ hβ hC₀
  set C := β * (Real.log 2 + Real.log 4) + K₁ + K₂
  have hlog : 0 ≤ β * (Real.log 2 + Real.log 4) :=
    mul_nonneg hβ (add_nonneg (Real.log_nonneg one_le_two) (Real.log_nonneg (by norm_num)))
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨n, hn, hn'⟩ := exists_nat_exp_le_pow hβ hε
  obtain ⟨A₀, hA₀⟩ := hn' C hC0
  obtain ⟨r₀, hr₀, hr₀A⟩ := exists_radius_of_le_log A₀
  refine ⟨r₀, hr₀, fun r hr Λ hΛ hUp ↦ ?_⟩
  have hr12 : 1 / 2 < r := hr₀.1.trans hr.1
  have hr0 : 0 < r := by linarith
  obtain ⟨hA0, hx, hκ, hpow⟩ := hA₀ _ (hr₀A r hr)
  set A := Real.log (1 / (1 - r)) with hAdef
  have hA : -Real.log (1 - r) = A := by rw [hAdef, one_div, Real.log_inv]
  set x := A / n
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hrx : 1 - r = Real.exp (-(n * x)) := one_sub_eq_exp hn hr.2
  set κ := (β * x + C) / A with hκdef
  have hκA : κ * A = β * x + C := by rw [hκdef, div_mul_cancel₀ _ hA0.ne']
  have hκ0 : 0 ≤ κ := div_nonneg (add_nonneg (mul_nonneg hβ hx0.le) hC0) hA0.le
  obtain ⟨S, hS⟩ := exists_centres hδ hΛ hr.2
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset ((hS a).1 ha).1
  rw [localChampagne_zero_eq hS]
  obtain ⟨u, hu, huc, -, hcirc, hbub, hω⟩ := exists_holes_solution hSD hr0 hr.2
  have h0 := zero_mem_holes (fun a ha ↦ ((hS a).1 ha).2.1) hr12
  rw [hω 0 h0]
  have hind : ∀ k ≤ n, ∀ z ∈ closure (holes S r), ‖z‖ = level x (n - k) →
      (1 - κ) ^ (k + 1) * (1 - (∑ a ∈ S with rho a z < δ₀, green a z) / (A * (1 - κ))) ≤
        u z := by
    intro k
    induction k with
    | zero =>
      intro _ z hz hzs
      rw [Nat.sub_zero, level_eq hrx] at hzs
      rw [zero_add, pow_one]
      have hK₁κ : K₁ / A ≤ κ := by
        refine div_le_div_of_nonneg_right ?_ hA0.le
        have := mul_nonneg hβ hx0.le
        linarith
      exact le_on_last_circle hΛ (hK₁ Λ hΛ hUp) hS hr0 hr.2 hu huc hcirc hbub
        hA hA0 hK₁κ (by linarith) z hz hzs
    | succ k ih =>
      intro hk z hz hzs
      have hkn : n - (k + 1) + 1 = n - k := by omega
      rw [pow_succ]
      refine ge_on_level_of_succ (j := n - (k + 1)) hΛ hδ₀' (hK₁ Λ hΛ hUp)
        (hK₂ Λ hΛ hUp) hS hx hr0 hrx (by omega) hu huc hbub hA hA0 hκ0 hκ (hκA.symm.le)
        (pow_nonneg (by linarith) _) (fun w hw hws ↦ ?_) z hz hzs
      rw [hkn] at hws
      exact ih (by omega) w hw hws
  have h := hind n le_rfl 0 (subset_closure h0) (by simp)
  have hg : (S.filter fun a ↦ rho a 0 < δ₀) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun a ha h ↦ ?_
    rw [rho_zero_right] at h
    linarith [((hS a).1 ha).2.1]
  rw [hg, Finset.sum_empty, zero_div, sub_zero, mul_one] at h
  exact hpow.trans h

end HMD

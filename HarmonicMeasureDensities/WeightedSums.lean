/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Annuli

/-!
# Estimates at good centres (second and fourth parts of the proof of Theorem 3.1)

One harmonic function `U = ∑ w_j U_j`, with explicit weights, is compared with the harmonic measure
of the bubbles.

## Implementation notes

* `U_j` is the sum of the Green functions of the centres with `s_j < |a| ≤ s_{j+1}`, and
  `w_j = q^{n-1-j} / A` or `q^{n-1-j} / (A + b)`, where `A = log (1 / (1 - r))`. The weights are
  chosen so that `weights_identity` gives the value `1` on the boundaries of the bubbles.
* Second part: `U ≥ 1` on the bubbles (`one_le_weightedGreen`) and `U(0)` is small
  (`weightedGreen_zero_le`). Fourth part: the opposite inequalities (`weightedGreen_le_one`,
  `le_weightedGreen_zero`).
* The tolerance `ε'` and the number `n` of annuli depend on `ε` and on the bound `B` of the
  densities, but not on `α` or `β` (`exists_exp_le_one_sub_pow`, `exists_inv_pow_le_exp`).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {S : Finset ℂ} {r x α β B δ δ₀ ε C₀ C₁ : ℝ} {n : ℕ}

/-- The weights of p. 918: if `q = 1 - b/a`, then `q^m + (b/a) ∑_{l < m} q^l = 1`. -/
theorem weights_identity (q : ℝ) (m : ℕ) : q ^ m + (1 - q) * ∑ l ∈ Finset.range m, q ^ l = 1 := by
  rw [mul_neg_geom_sum]
  ring

/-! ## The annuli and the weights -/

/-- The centres in the annulus `s_j < |a| ≤ s_{j+1}`. -/
private def annulusPts (S : Finset ℂ) (x : ℝ) (j : ℕ) : Finset ℂ :=
  S.filter fun a ↦ level x j < ‖a‖ ∧ ‖a‖ ≤ level x (j + 1)

/-- The centres of an annulus are centres of bubbles. -/
private theorem annulusPts_subset (j : ℕ) : annulusPts S x j ⊆ S := Finset.filter_subset _ _

/-- The first `m` annuli make up the disk `|a| ≤ s_m`. -/
private theorem sum_annuli (hx : 0 ≤ x) (hS : ∀ a ∈ S, 0 < ‖a‖) (f : ℂ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ a ∈ annulusPts S x j, f a = ∑ a ∈ S with ‖a‖ ≤ level x m, f a := by
  induction m with
  | zero =>
    have h : (S.filter fun a ↦ ‖a‖ ≤ level x 0) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun a ha h ↦ ?_
      rw [level_zero] at h
      linarith [hS a ha]
    rw [h, Finset.sum_empty, Finset.sum_range_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, annulusPts, Finset.sum_filter, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hm := level_mono hx m.le_succ
    by_cases h : ‖a‖ ≤ level x m
    · rw [ite_eq_left h, ite_eq_right (fun h' ↦ h'.1.not_ge h), ite_eq_left (h.trans hm), add_zero]
    · rw [ite_eq_right h, zero_add]
      simp only [not_le.1 h, true_and]

/-- All the annuli together make up `S`. -/
private theorem sum_all_annuli (hx : 0 ≤ x) (hS : ∀ a ∈ S, 0 < ‖a‖ ∧ ‖a‖ ≤ level x n)
    (f : ℂ → ℝ) : ∑ j ∈ Finset.range n, ∑ a ∈ annulusPts S x j, f a = ∑ a ∈ S, f a := by
  rw [sum_annuli hx (fun a ha ↦ (hS a ha).1), Finset.filter_true_of_mem fun a ha ↦ (hS a ha).2]

/-- Every centre lies in one of the annuli. -/
private theorem exists_mem_annulusPts {c : ℂ} (hc : c ∈ S) (h0 : 0 < ‖c‖)
    (hn : ‖c‖ ≤ level x n) : ∃ i < n, c ∈ annulusPts S x i := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m ≤ n, ¬‖c‖ ≤ level x m := by
    intro m
    induction m with
    | zero =>
      intro _ h'
      rw [level_zero] at h'
      linarith
    | succ m ih =>
      intro hm h'
      exact hcon m (by omega)
        (Finset.mem_filter.2 ⟨hc, not_le.1 (ih (by omega)), h'⟩)
  exact key n le_rfl hn

/-- The weights of the annuli beyond the `i`-th one. -/
private theorem tail_identity (q : ℝ) {i : ℕ} (hi : i < n) :
    q ^ (n - 1 - i) + (1 - q) * ∑ j ∈ Finset.Ico (i + 1) n, q ^ (n - 1 - j) = 1 := by
  have h : ∑ j ∈ Finset.Ico (i + 1) n, q ^ (n - 1 - j) =
      ∑ l ∈ Finset.range (n - 1 - i), q ^ l := by
    rw [Finset.sum_Ico_eq_sum_range, show n - (i + 1) = n - 1 - i by omega,
      ← Finset.sum_range_reflect (fun l ↦ q ^ l)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    omega
  rw [h]
  exact weights_identity q _

/-- The total weight. -/
private theorem total_identity (q : ℝ) (n : ℕ) :
    (1 - q) * ∑ j ∈ Finset.range n, q ^ (n - 1 - j) = 1 - q ^ n := by
  rw [Finset.sum_range_reflect (fun l ↦ q ^ l)]
  exact mul_neg_geom_sum q n

/-- `U = ∑ w_j U_j`, the combination of the sums of Green functions over the annuli. -/
private def weightedGreen (S : Finset ℂ) (x : ℝ) (n : ℕ) (w : ℕ → ℝ) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.range n, w j * ∑ a ∈ annulusPts S x j, green a z

/-- `U` is harmonic in the domain. -/
private theorem harmonicOnNhd_weightedGreen (hSD : (S : Set ℂ) ⊆ 𝔻) (hr1 : r < 1)
    (w : ℕ → ℝ) : HarmonicOnNhd (weightedGreen S x n w) (holes S r) :=
  harmonicOnNhd_sum_mul _ w fun j _ ↦
    harmonicOnNhd_sum_green_holes hSD hr1 (annulusPts_subset j)

/-- `U` is continuous on the closure of the domain. -/
private theorem continuousOn_weightedGreen (hSD : (S : Set ℂ) ⊆ 𝔻) (hr1 : r < 1)
    (w : ℕ → ℝ) : ContinuousOn (weightedGreen S x n w) (closure (holes S r)) :=
  continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
    (continuousOn_sum_green_holes hSD hr1 (annulusPts_subset j))

/-- `U` vanishes on the unit circle. -/
private theorem weightedGreen_eq_zero (hSD : (S : Set ℂ) ⊆ 𝔻) (w : ℕ → ℝ) {z : ℂ}
    (hz : ‖z‖ = 1) : weightedGreen S x n w z = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rw [sum_green_eq_zero (fun a ha ↦ hSD (annulusPts_subset j ha)) hz, mul_zero]

/-! ## The second part -/

/-- `U ≥ 1` on the boundaries of the bubbles (second part). -/
private theorem one_le_weightedGreen {b q A : ℝ} {c z : ℂ} {i : ℕ}
    (hSD : (S : Set ℂ) ⊆ 𝔻) (hx : 3 * Real.log 2 ≤ x) (hr : 1 - r = Real.exp (-(n * x)))
    (hA : -Real.log (1 - r) = A) (hA0 : 0 < A) (hq : q = 1 - b / A) (hq0 : 0 ≤ q)
    (hlow : ∀ j < n, ∀ z : ℂ, ‖z‖ ≤ 1 - Real.exp (-(j * x)) / 2 →
      b ≤ ∑ a ∈ annulusPts S x j, green a z)
    (hi : i < n) (hc : c ∈ annulusPts S x i) (hz : ‖z‖ < 1) (hcz : rho c z = 1 - r) :
    1 ≤ weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / A) z := by
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 hz
  have hcS := annulusPts_subset i hc
  have hw : ∀ j, 0 ≤ q ^ (n - 1 - j) / A := fun j ↦ div_nonneg (pow_nonneg hq0 _) hA0.le
  have hG : ∀ j, ∀ a ∈ annulusPts S x j, 0 ≤ green a z := fun j a ha ↦
    green_nonneg (hSD (annulusPts_subset j ha)) (ball_subset_closedBall hz1)
  have hr8 : 1 - r ≤ 1 / 3 := by
    have h1 := exp_neg_le_eighth hx
    have h2 := exp_level_anti hx0.le (show 1 ≤ n by omega)
    rw [Nat.cast_one, one_mul] at h2
    linarith
  set T : ℕ → ℝ := fun j ↦ q ^ (n - 1 - j) / A * ∑ a ∈ annulusPts S x j, green a z
  have hT0 : ∀ j, 0 ≤ T j := fun j ↦ mul_nonneg (hw j) (Finset.sum_nonneg (hG j))
  have hsplit : T i + ∑ j ∈ Finset.Ico (i + 1) n, T j ≤ ∑ j ∈ Finset.range n, T j := by
    rw [← Finset.sum_range_add_sum_Ico T (Nat.succ_le_of_lt hi), Finset.sum_range_succ]
    exact add_le_add (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hT0 j)) le_rfl
  have hTi : q ^ (n - 1 - i) ≤ T i := by
    have h1 : A ≤ ∑ a ∈ annulusPts S x i, green a z := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun a ↦ green a z) (hG i) hc)
      rw [green_eq_of_rho_eq hcz, hA]
    exact (div_mul_cancel₀ _ hA0.ne').symm.le.trans (mul_le_mul_of_nonneg_left h1 (hw i))
  have hTj : ∀ j ∈ Finset.Ico (i + 1) n, b / A * q ^ (n - 1 - j) ≤ T j := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    have h1 := (one_sub_norm_of_rho_le (hSD hcS) hz1 (hcz ▸ hr8)).2
    have h2 := (Finset.mem_filter.1 hc).2.2
    have h3 := exp_level_anti hx0.le hj.1
    rw [level] at h2
    refine le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hlow j hj.2 z ?_) (hw j))
    linarith
  refine le_trans ?_ hsplit
  refine (tail_identity q hi).symm.le.trans (add_le_add hTi ?_)
  have h1q : 1 - q = b / A := by rw [hq]; ring
  rw [h1q, Finset.mul_sum]
  exact Finset.sum_le_sum hTj

/-- `U(0) ≤ 1 - q^n + ε'+ C / a` (second part). -/
private theorem weightedGreen_zero_le {b q A E : ℝ} (hA0 : 0 < A) (hq : q = 1 - b / A)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlow : ∀ j < n, b ≤ ∑ a ∈ annulusPts S x j, green a 0)
    (htot : ∑ j ∈ Finset.range n, ∑ a ∈ annulusPts S x j, green a 0 - n * b ≤ E) :
    weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / A) 0 ≤ 1 - q ^ n + E / A := by
  set G : ℕ → ℝ := fun j ↦ ∑ a ∈ annulusPts S x j, green a 0
  have h1 : ∀ j ∈ Finset.range n,
      q ^ (n - 1 - j) / A * G j ≤ b / A * q ^ (n - 1 - j) + A⁻¹ * (G j - b) := fun j hj ↦ by
    have h2 : q ^ (n - 1 - j) / A ≤ A⁻¹ := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hq0 hq1) hA0.le
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (hlow j (Finset.mem_range.1 hj)))
    have h4 : q ^ (n - 1 - j) / A * G j =
        b / A * q ^ (n - 1 - j) + q ^ (n - 1 - j) / A * (G j - b) := by ring
    rw [h4]
    exact add_le_add le_rfl h3
  refine (Finset.sum_le_sum h1).trans ?_
  have h1q : b / A = 1 - q := by rw [hq]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1q, total_identity,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_eq_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right htot hA0.le)

/-- The estimate of the second part for a given number `n` of annuli. -/
private theorem pow_sub_le_harmonicMeasure {K ε' A : ℝ} (hα : 0 ≤ α) (hαn : α ≤ n)
    (hK0 : 0 ≤ K)
    (hK : LEAnnulusSum Λ α K)
    (hΛ : SepBy δ Λ) (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r)
    (hr12 : 1 / 2 < r) (hr1 : r < 1) (hx : 3 * Real.log 2 ≤ x)
    (hr : 1 - r = Real.exp (-(n * x))) (hA : -Real.log (1 - r) = A) (hA0 : 0 < A)
    (htot : ∑ a ∈ S, green a 0 ≤ (α + ε') * A + C₀) :
    (1 - α / n) ^ n - ε' - (C₀ + n * (2 * α * Real.log 2 + K)) / A ≤
      (harmonicMeasure (holes S r) 0).real (sphere (0 : ℂ) 1) := by
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hnx : n * x = A := by rw [← hA, hr, Real.log_exp, neg_neg]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hnx
    linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  set C := 2 * α * Real.log 2 + K
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (by linarith) (Real.log_pos one_lt_two).le) hK0
  set b := max 0 (α * x - C)
  set q := 1 - b / A with hq
  have hbα : b ≤ α * x := max_le (mul_nonneg hα hx0.le) (by linarith)
  have hbA : b / A ≤ α / n := by
    rw [div_le_div_iff₀ hA0 hnR, ← hnx]
    exact (mul_le_mul_of_nonneg_right hbα hnR.le).trans_eq (by ring)
  have hαn1 : α / n ≤ 1 := (div_le_one hnR).2 hαn
  have hb0 : 0 ≤ b := le_max_left _ _
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := sub_le_self _ (div_nonneg hb0 hA0.le)
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset ((hS a).1 ha).1
  have hlast := level_eq hr
  have hSn : ∀ a ∈ S, 0 < ‖a‖ ∧ ‖a‖ ≤ level x n := fun a ha ↦ by
    have := (hS a).1 ha
    exact ⟨by linarith [this.2.1], hlast.symm ▸ this.2.2.le⟩
  have hlow : ∀ j < n, ∀ z : ℂ, ‖z‖ ≤ 1 - Real.exp (-(j * x)) / 2 →
      b ≤ ∑ a ∈ annulusPts S x j, green a z := fun j hj z hz ↦ by
    have hz1 : ‖z‖ ≤ 1 := by linarith [Real.exp_pos (-(j * x))]
    refine max_le (sum_green_nonneg (fun a ha ↦ hSD (annulusPts_subset j ha)) hz1) ?_
    refine le_sum_green_level hK hΛ hS hx (j := j) ?_ (annulusPts_subset j)
      (fun a ha h1 h2 ↦ Finset.mem_filter.2 ⟨ha, h1, h2.trans ?_⟩) hz
    · rw [hr]
      exact exp_level_anti hx0.le hj
    · rw [level]
      linarith [Real.exp_pos (-(((j + 1 : ℕ) : ℝ) * x))]
  obtain ⟨u, hu, huc, -, hcirc, hbub, hω⟩ := exists_holes_solution hSD hr0 hr1
  have h0 := zero_mem_holes (fun a ha ↦ ((hS a).1 ha).2.1) hr12
  rw [hω 0 h0]
  set U := weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / A) with hU
  have hcmp : ∀ z ∈ closure (holes S r), 1 - 1 * U z ≤ u z := by
    refine le_on_holes hSD hr0 (harmonicOnNhd_const_sub_mul _ _
      (harmonicOnNhd_weightedGreen hSD hr1 _))
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_weightedGreen hSD hr1 _)))
      hu huc (fun z hz h ↦ ?_) (fun z hz h c hc hcz ↦ ?_)
    · rw [hU, weightedGreen_eq_zero hSD _ h, hcirc z hz h, mul_zero, sub_zero]
    · obtain ⟨i, hi, hci⟩ := exists_mem_annulusPts hc (hSn c hc).1 (hSn c hc).2
      rw [hbub z hz c hc hcz, one_mul, sub_nonpos]
      exact one_le_weightedGreen hSD hx hr hA hA0 hq hq0 hlow hi hci h hcz
  have hU0 : U 0 ≤ 1 - q ^ n + (ε' * A + C₀ + n * C) / A := by
    refine weightedGreen_zero_le hA0 hq hq0 hq1 (fun j hj ↦ hlow j hj 0 ?_) ?_
    · rw [norm_zero]
      linarith [exp_level_le_one hx0.le j]
    · rw [sum_all_annuli hx0.le hSn]
      have h1 : n * (α * x - C) ≤ n * b :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hnR.le
      have h2 : (n : ℝ) * (α * x - C) = α * A - n * C := by
        rw [← hnx]
        ring
      linarith
  have h1 := hcmp 0 (subset_closure h0)
  have h2 : (1 - α / n) ^ n ≤ q ^ n :=
    pow_le_pow_left₀ (sub_nonneg.2 hαn1) (sub_le_sub_left hbA 1) n
  have h3 : (ε' * A + C₀ + n * C) / A = ε' + (C₀ + n * C) / A := by
    rw [add_assoc, add_div, mul_div_cancel_right₀ _ hA0.ne']
  linarith

/-- The choice of the tolerance and of the number of annuli in the second part. -/
private theorem exists_exp_le_one_sub_pow (B : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ α ∈ Icc 0 B,
      α ≤ n ∧ Real.exp (-(α + ε)) + 2 * ε' ≤ (1 - α / n) ^ n := by
  refine ⟨Real.exp (-(B + ε)) * ε / 4, by positivity, ?_⟩
  set B' := max B 0
  have hB'0 : 0 ≤ B' := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (max (2 * B') (2 * B' * (B' + ε / 2) / ε)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 * B' < n := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn)
  have hn3 : 2 * B' * (B' + ε / 2) < n * ε :=
    (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨n, by exact_mod_cast hn1.le, fun α hα ↦ ?_⟩
  have hαB : α ≤ B' := hα.2.trans (le_max_left _ _)
  have hα0 := hα.1
  have hαn : α < n := by linarith
  refine ⟨hαn.le, ?_⟩
  have h1 := exp_neg_div_le_one_sub (t := α / n) ((div_lt_one hn0).2 hαn)
  have h2 : Real.exp (-(α + ε / 2)) ≤ (1 - α / n) ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 n)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_neg, neg_le_neg_iff]
    have hnα : 0 < n - α := by linarith
    have h3 : α / n / (1 - α / n) = α / (n - α) := by field_simp
    rw [h3, ← mul_div_assoc, div_le_iff₀ hnα]
    have h4 : α * (α + ε / 2) ≤ B' * (B' + ε / 2) :=
      mul_le_mul hαB (by linarith) (by linarith) hB'0
    linarith
  refine le_trans ?_ h2
  have h5 : Real.exp (-(α + ε / 2)) = Real.exp (-(α + ε)) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 : Real.exp (-(B + ε)) ≤ Real.exp (-(α + ε)) :=
    Real.exp_le_exp.2 (by linarith [hα.2])
  have h7 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε / 2))
    (Real.exp_pos (-(α + ε))).le
  have h8 := mul_le_mul_of_nonneg_right h6 hε.le
  rw [h5]
  linarith

/-- Second part (`D_h⁻ ≤ D⁻`): at a centre where the total sum is as small as possible,
`ω(0, ∂𝔻, Ω(Λ; 0, r)) ≥ e^{-(α + ε)}`. The tolerance `ε'` does not depend on `α ∈ [0, B]`. -/
theorem exists_harmonicMeasure_ge_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ α ∈ Icc 0 B, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ →
      (∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) →
        ∑ a ∈ F, green a 0 ≤ (α + ε') * Real.log (1 / (1 - r)) + C₀) →
      Real.exp (-(α + ε)) ≤
        (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) := by
  obtain ⟨ε', hε', n, hn, hpow⟩ := exists_exp_le_one_sub_pow B hε
  refine ⟨ε', hε', fun α hα C₀ hC₀ ↦ ?_⟩
  obtain ⟨hαn, hpow⟩ := hpow α hα
  obtain ⟨K, hK0, hK⟩ := exists_le_sum_green_annulus hδ hδ1 hα.1 hC₀
  set A₀ := max (3 * Real.log 2 * n) (max 1 ((C₀ + n * (2 * α * Real.log 2 + K)) / ε'))
  obtain ⟨r₀, hr₀, hr₀A⟩ := exists_radius_of_le_log A₀
  refine ⟨r₀, hr₀, fun r hr Λ hΛ hL hsum ↦ ?_⟩
  have hr12 : 1 / 2 < r := hr₀.1.trans hr.1
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hAA := hr₀A r hr
  set A := Real.log (1 / (1 - r)) with hAdef
  have hA : -Real.log (1 - r) = A := by rw [hAdef, one_div, Real.log_inv]
  have hA1 : 3 * Real.log 2 * n ≤ A := (le_max_left _ _).trans hAA
  have hA2 : 1 ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hAA)
  have hA3 : (C₀ + n * (2 * α * Real.log 2 + K)) / ε' ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hAA)
  have hA0 : 0 < A := by linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrx : 1 - r = Real.exp (-(n * (A / n))) := one_sub_eq_exp hn hr.2
  obtain ⟨S, hS⟩ := exists_centres hδ hΛ hr.2
  rw [localChampagne_zero_eq hS]
  have h := pow_sub_le_harmonicMeasure hα.1 hαn hK0 (hK Λ hΛ hL) hΛ hS hr12 hr.2
    ((le_div_iff₀ hnR).2 hA1) hrx hA hA0 (hsum S fun a ha ↦ (hS a).1 ha)
  have hsmall : (C₀ + n * (2 * α * Real.log 2 + K)) / A ≤ ε' :=
    (div_le_iff₀ hA0).2 (((div_le_iff₀ hε').1 hA3).trans_eq (mul_comm _ _))
  linarith

/-! ## The fourth part -/

/-- `U ≤ 1` on the boundaries of the bubbles (fourth part). -/
private theorem weightedGreen_le_one {b q A K₁ K₂ : ℝ} {c z : ℂ} {i : ℕ}
    (hΛ : SepBy δ Λ) (hδ₀ : δ₀ ≤ δ / 2) (hδ₀' : δ₀ ≤ 1 / 3)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hK₂ : AnnulusSumLE Λ β δ₀ K₂)
    (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) (hβ : 0 ≤ β)
    (hx : 3 * Real.log 2 ≤ x) (hr0 : 0 < r) (hr1 : r < 1) (hrδ : 1 - r < δ₀)
    (hA : -Real.log (1 - r) = A) (hA0 : 0 < A) (hb : 0 ≤ b)
    (hbK₁ : β * (x + Real.log 2) + K₁ ≤ b) (hbK₂ : β * x + K₂ ≤ b) (hq : q = A / (A + b))
    (hi : i < n) (hc : c ∈ annulusPts S x i) (hz : ‖z‖ < 1)
    (hzc : z ∈ closure (holes S r)) (hcz : rho c z = 1 - r) :
    weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / (A + b)) z ≤ 1 := by
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.2 hz
  have hcS := annulusPts_subset i hc
  have hSΛ : ∀ a ∈ S, a ∈ Λ := fun a ha ↦ ((hS a).1 ha).1
  have hSD : ∀ a ∈ S, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ a ha)
  have hAb : 0 < A + b := by linarith
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hA0.le hAb.le
  have hq1 : q ≤ 1 := hq ▸ (div_le_one hAb).2 (by linarith)
  have hw : ∀ j, 0 ≤ q ^ (n - 1 - j) / (A + b) := fun j ↦
    div_nonneg (pow_nonneg hq0 _) hAb.le
  have hG : ∀ j, ∀ a ∈ annulusPts S x j, 0 ≤ green a z := fun j a ha ↦
    green_nonneg (hSD a (annulusPts_subset j ha)) (ball_subset_closedBall hz1)
  have hci := (Finset.mem_filter.1 hc).2
  set G : ℕ → ℝ := fun j ↦ ∑ a ∈ annulusPts S x j, green a z with hGdef
  have hfar : ∀ j ∈ Finset.Ico (i + 1) n,
      q ^ (n - 1 - j) / (A + b) * G j ≤ b / (A + b) * q ^ (n - 1 - j) := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (show G j ≤ b from ?_) (hw j)) (by ring)
    refine (hK₂ (level x j) (level x (j + 1))
      (level_nonneg hx0.le j) (level_mono hx0.le j.le_succ) (level_lt_one x _) z hz1 _
      fun a ha ↦ ?_).trans (le_of_eq_of_le ?_ hbK₂)
    · have ha' := Finset.mem_filter.1 ha
      refine ⟨hSΛ a ha'.1, ha'.2.1, ha'.2.2, le_of_not_gt fun h ↦ ?_⟩
      have := eq_of_rho_lt hΛ hδ₀ (hSΛ a ha'.1) (hSΛ c hcS) hz1 h (hcz.trans_lt hrδ)
      subst this
      exact (hci.2.trans (level_mono hx0.le hj.1)).not_gt ha'.2.1
    · rw [log_level_ratio]
  have hnear : ∑ j ∈ Finset.range (i + 1), G j ≤ A + b := by
    rw [hGdef, sum_annuli hx0.le fun a ha ↦ by linarith [((hS a).1 ha).2.1]]
    refine (sum_green_le_add hΛ hδ₀ hSΛ (Finset.filter_subset _ _) hr0 hr1 hzc hz).trans ?_
    rw [hA]
    refine add_le_add le_rfl (le_trans ?_ hbK₁)
    refine (hK₁ (level x (i + 1)) ⟨level_nonneg hx0.le _, level_lt_one x _⟩ z hz1 _
      fun a ha ↦ ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hβ) le_rfl)
    · rw [Finset.mem_filter, Finset.mem_filter] at ha
      exact ⟨hSΛ a ha.1.1, ha.1.2, ha.2⟩
    · exact add_nonneg hx0.le (Real.log_pos one_lt_two).le
    · have h1 := (one_sub_norm_of_rho_le (hSD c hcS) hz1
        (by rw [hcz]; linarith)).1
      have h2 : 1 - ‖z‖ ≤ 2 * Real.exp (-(i * x)) := by
        have := hci.1
        rw [level] at this
        linarith
      have h3 : (1 - level x (i + 1)) = 1 * Real.exp (-(((i + 1 : ℕ) : ℝ) * x)) := by
        rw [level, sub_sub_cancel, one_mul]
      rw [h3]
      refine (Real.log_le_log (div_pos (by linarith) (by positivity))
        (div_le_div_of_nonneg_right h2 (by positivity))).trans_eq ?_
      rw [log_exp_ratio two_pos one_pos, div_one]
      push_cast
      ring
  have hnear' : ∑ j ∈ Finset.range (i + 1), q ^ (n - 1 - j) / (A + b) * G j ≤
      q ^ (n - 1 - i) := by
    have h1 : ∀ j ∈ Finset.range (i + 1),
        q ^ (n - 1 - j) / (A + b) * G j ≤ q ^ (n - 1 - i) / (A + b) * G j := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_of_le_one hq0 hq1 (by omega)) hAb.le) (Finset.sum_nonneg (hG j))
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hnear (hw i)).trans_eq (div_mul_cancel₀ _ hAb.ne')
  rw [weightedGreen, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hi)]
  refine (add_le_add hnear' (Finset.sum_le_sum hfar)).trans_eq ?_
  have h1q : b / (A + b) = 1 - q := by
    rw [hq]
    field_simp
    ring
  rw [← Finset.mul_sum, h1q]
  exact tail_identity q hi

/-- `U(0) ≥ 1 - q^n - ε' - C / a` (fourth part). -/
private theorem le_weightedGreen_zero {b q A E : ℝ} (hA0 : 0 < A) (hb : 0 ≤ b)
    (hq : q = A / (A + b)) (hupp : ∀ j < n, ∑ a ∈ annulusPts S x j, green a 0 ≤ b)
    (htot : n * b - ∑ j ∈ Finset.range n, ∑ a ∈ annulusPts S x j, green a 0 ≤ E) (hE : 0 ≤ E) :
    1 - q ^ n - E / A ≤ weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / (A + b)) 0 := by
  have hAb : 0 < A + b := by linarith
  have hq0 : 0 ≤ q := hq ▸ div_nonneg hA0.le hAb.le
  have hq1 : q ≤ 1 := hq ▸ (div_le_one hAb).2 (by linarith)
  set G : ℕ → ℝ := fun j ↦ ∑ a ∈ annulusPts S x j, green a 0
  have h1 : ∀ j ∈ Finset.range n,
      b / (A + b) * q ^ (n - 1 - j) - (A + b)⁻¹ * (b - G j) ≤
        q ^ (n - 1 - j) / (A + b) * G j := fun j hj ↦ by
    have h2 : q ^ (n - 1 - j) / (A + b) ≤ (A + b)⁻¹ := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hq0 hq1) hAb.le
    have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 (hupp j (Finset.mem_range.1 hj)))
    have h4 : q ^ (n - 1 - j) / (A + b) * G j =
        b / (A + b) * q ^ (n - 1 - j) - q ^ (n - 1 - j) / (A + b) * (b - G j) := by ring
    rw [h4]
    exact sub_le_sub_left h3 _
  refine le_trans ?_ (Finset.sum_le_sum h1)
  have h1q : b / (A + b) = 1 - q := by
    rw [hq]
    field_simp
    ring
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1q, total_identity,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_eq_div]
  refine sub_le_sub_left ((div_le_div_of_nonneg_right htot hAb.le).trans ?_) _
  exact div_le_div_of_nonneg_left hE hA0 (by linarith)

/-- The estimate of the fourth part for a given number `n` of annuli. -/
private theorem harmonicMeasure_le_pow_add {K₁ K₂ ε' A : ℝ} (hβ : 0 ≤ β)
    (hC₀ : 0 ≤ C₀) (hε' : 0 ≤ ε') (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (hδ₀ : δ₀ ≤ δ / 2)
    (hδ₀' : δ₀ ≤ 1 / 3)
    (hK₁ : DiskSumLE Λ β δ₀ K₁)
    (hK₂ : AnnulusSumLE Λ β δ₀ K₂)
    (hΛ : SepBy δ Λ) (hS : ∀ a, a ∈ S ↔ a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r)
    (hr12 : 1 / 2 < r) (hr1 : r < 1) (hrδ : 1 - r < δ₀) (hx : 3 * Real.log 2 ≤ x)
    (hr : 1 - r = Real.exp (-(n * x))) (hA : -Real.log (1 - r) = A) (hA0 : 0 < A)
    (htot : (β - ε') * A - C₀ ≤ ∑ a ∈ S, green a 0) :
    (harmonicMeasure (holes S r) 0).real (sphere (0 : ℂ) 1) ≤
      ((1 + β / n) ^ n)⁻¹ + ε' + (C₀ + n * (K₁ + K₂ + β * Real.log 2)) / A := by
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith [Real.log_pos one_lt_two]
  have hnx : n * x = A := by rw [← hA, hr, Real.log_exp, neg_neg]
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_mul] at hnx
    linarith
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  set C := K₁ + K₂ + β * Real.log 2
  have hlog : 0 ≤ β * Real.log 2 := mul_nonneg hβ (Real.log_pos one_lt_two).le
  have hC0 : 0 ≤ C := by linarith
  set b := β * x + C with hb
  have hb0 : 0 ≤ b := add_nonneg (mul_nonneg hβ hx0.le) hC0
  set q := A / (A + b) with hq
  have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset ((hS a).1 ha).1
  have hlast := level_eq hr
  have hSn : ∀ a ∈ S, 0 < ‖a‖ ∧ ‖a‖ ≤ level x n := fun a ha ↦ by
    have := (hS a).1 ha
    exact ⟨by linarith [this.2.1], hlast.symm ▸ this.2.2.le⟩
  obtain ⟨u, hu, huc, -, hcirc, hbub, hω⟩ := exists_holes_solution hSD hr0 hr1
  have h0 := zero_mem_holes (fun a ha ↦ ((hS a).1 ha).2.1) hr12
  rw [hω 0 h0]
  set U := weightedGreen S x n (fun j ↦ q ^ (n - 1 - j) / (A + b)) with hU
  have hcmp : ∀ z ∈ closure (holes S r), u z ≤ 1 - 1 * U z := by
    refine le_on_holes hSD hr0 hu huc (harmonicOnNhd_const_sub_mul _ _
      (harmonicOnNhd_weightedGreen hSD hr1 _))
      (continuousOn_const.sub (continuousOn_const.mul (continuousOn_weightedGreen hSD hr1 _)))
      (fun z hz h ↦ ?_) (fun z hz h c hc hcz ↦ ?_)
    · rw [hU, weightedGreen_eq_zero hSD _ h, hcirc z hz h, mul_zero, sub_zero]
    · obtain ⟨i, hi, hci⟩ := exists_mem_annulusPts hc (hSn c hc).1 (hSn c hc).2
      rw [hbub z hz c hc hcz, one_mul, sub_nonneg]
      exact weightedGreen_le_one hΛ hδ₀ hδ₀' hK₁ hK₂ hS hβ hx hr0 hr1 hrδ hA hA0 hb0
        (by linarith) (by linarith) hq hi hci h hz hcz
  have hU0 : 1 - q ^ n - (ε' * A + C₀ + n * C) / A ≤ U 0 := by
    refine le_weightedGreen_zero hA0 hb0 hq (fun j _ ↦ ?_) ?_
      (add_nonneg (add_nonneg (mul_nonneg hε' hA0.le) hC₀) (mul_nonneg hnR.le hC0))
    · refine (hK₂ (level x j) (level x (j + 1))
        (level_nonneg hx0.le j) (level_mono hx0.le j.le_succ) (level_lt_one x _) 0
        (mem_ball_self one_pos) _ fun a ha ↦ ?_).trans ?_
      · have ha' := Finset.mem_filter.1 ha
        have := (hS a).1 ha'.1
        refine ⟨this.1, ha'.2.1, ha'.2.2, ?_⟩
        rw [rho_zero_right]
        linarith [this.2.1]
      · rw [log_level_ratio]
        linarith
    · rw [sum_all_annuli hx0.le hSn]
      have h2 : (n : ℝ) * b = β * A + n * C := by
        rw [hb, ← hnx]
        ring
      linarith
  have h1 := hcmp 0 (subset_closure h0)
  have h2 : q ^ n ≤ ((1 + β / n) ^ n)⁻¹ := by
    have hβn : 0 < 1 + β / n := by
      have := div_nonneg hβ hnR.le
      linarith
    rw [← inv_pow]
    refine pow_le_pow_left₀ (div_nonneg hA0.le (by linarith)) ?_ n
    have h3 : β / n ≤ b / A := by
      rw [div_le_div_iff₀ hnR hA0, ← hnx]
      have := mul_nonneg hC0 hnR.le
      linarith
    have h4 : q = (1 + b / A)⁻¹ := by
      rw [hq]
      field_simp
    refine (le_of_eq h4).trans ?_
    exact inv_anti₀ hβn (add_le_add le_rfl h3)
  have h3 : (ε' * A + C₀ + n * C) / A = ε' + (C₀ + n * C) / A := by
    rw [add_assoc, add_div, mul_div_cancel_right₀ _ hA0.ne']
  linarith

/-- The choice of the tolerance and of the number of annuli in the fourth part. -/
private theorem exists_inv_pow_le_exp (B : ℝ) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∃ n : ℕ, 1 ≤ n ∧ ∀ β ∈ Icc 0 B,
      ((1 + β / n) ^ n)⁻¹ + 2 * ε' ≤ Real.exp (-(β - ε)) := by
  refine ⟨Real.exp (-B) * ε / 4, by positivity, ?_⟩
  set B' := max B 0
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 * B' * B' / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 * B' * B' < n * ε := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn)
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨n, by exact_mod_cast hn1.le, fun β hβ ↦ ?_⟩
  have hβB : β ≤ B' := hβ.2.trans (le_max_left _ _)
  have hβ0 := hβ.1
  have hy : 0 ≤ β / n := div_nonneg hβ0 hn0.le
  have h1 := exp_neg_div_le_one_sub (t := -(β / n)) (by linarith)
  rw [sub_neg_eq_add, neg_div, neg_neg] at h1
  have h2 : Real.exp (β - ε / 2) ≤ (1 + β / n) ^ n := by
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h1 n)
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have hnβ : (0 : ℝ) < n + β := by linarith
    have h3 : β / n / (1 + β / n) = β / (n + β) := by field_simp
    rw [h3, ← mul_div_assoc, le_div_iff₀ hnβ]
    have h4 : β * β ≤ B' * B' := mul_self_le_mul_self hβ0 hβB
    have h5 := mul_nonneg hε.le hβ0
    linarith
  have h6 : ((1 + β / n) ^ n)⁻¹ ≤ Real.exp (-(β - ε / 2)) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) h2
  have h7 : Real.exp (-(β - ε)) = Real.exp (-(β - ε / 2)) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]
    ring_nf
  have h8 : Real.exp (-B) ≤ Real.exp (-(β - ε / 2)) :=
    Real.exp_le_exp.2 (by linarith [hβ.2])
  have h9 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ε / 2))
    (Real.exp_pos (-(β - ε / 2))).le
  have h10 := mul_le_mul_of_nonneg_right h8 hε.le
  rw [h7]
  linarith

/-- Fourth part (`D⁺ ≤ D_h⁺`): at a centre where the total sum is as large as possible,
`ω(0, ∂𝔻, Ω(Λ; 0, r)) ≤ e^{-(β - ε)}`. The tolerance `ε'` does not depend on `β ∈ [0, B]`. -/
theorem exists_harmonicMeasure_le_of_center (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) :
    ∃ ε' : ℝ, 0 < ε' ∧ ∀ β ∈ Icc 0 B, ∀ C₀ : ℝ, 0 ≤ C₀ →
      ∃ r₀ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Ioo r₀ 1, ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ →
      (∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) ∧
        (β - ε') * Real.log (1 / (1 - r)) - C₀ ≤ ∑ a ∈ F, green a 0) →
      (harmonicMeasure (localChampagne Λ 0 r) 0).real (sphere (0 : ℂ) 1) ≤
        Real.exp (-(β - ε)) := by
  obtain ⟨ε', hε', n, hn, hpow⟩ := exists_inv_pow_le_exp B hε
  refine ⟨ε', hε', fun β hβ C₀ hC₀ ↦ ?_⟩
  have hδ₀ : 0 < min (δ / 2) (1 / 3) := lt_min (by linarith) (by norm_num)
  set δ₀ := min (δ / 2) (1 / 3)
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_sum_green_le (β := β) hδ hδ1 hδ₀ hC₀
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_sum_green_annulus_le hδ hδ1 hδ₀ hβ.1 hC₀
  set C := K₁ + K₂ + β * Real.log 2
  set A₀ := max (3 * Real.log 2 * n) (max (1 - Real.log δ₀) ((C₀ + n * C) / ε'))
  obtain ⟨r₀, hr₀, hr₀A⟩ := exists_radius_of_le_log A₀
  refine ⟨r₀, hr₀, fun r hr Λ hΛ hUp hsum ↦ ?_⟩
  have hr12 : 1 / 2 < r := hr₀.1.trans hr.1
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hAA := hr₀A r hr
  set A := Real.log (1 / (1 - r)) with hAdef
  have hA : -Real.log (1 - r) = A := by rw [hAdef, one_div, Real.log_inv]
  have hA1 : 3 * Real.log 2 * n ≤ A := (le_max_left _ _).trans hAA
  have hA2 : 1 - Real.log δ₀ ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans hAA)
  have hA3 : (C₀ + n * C) / ε' ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hAA)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA0 : 0 < A := lt_of_lt_of_le
    (mul_pos (mul_pos three_pos (Real.log_pos one_lt_two)) hnR) hA1
  have hrδ : 1 - r < δ₀ := (Real.log_lt_log_iff h1r hδ₀).1 (by linarith)
  have hrx : 1 - r = Real.exp (-(n * (A / n))) := one_sub_eq_exp hn hr.2
  obtain ⟨S, hS⟩ := exists_centres hδ hΛ hr.2
  rw [localChampagne_zero_eq hS]
  have htot : (β - ε') * A - C₀ ≤ ∑ a ∈ S, green a 0 := by
    obtain ⟨F, hF, h⟩ := hsum
    refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ (hS a).2 (hF a ha))
      fun a ha _ ↦ green_nonneg (hΛ.subset ((hS a).1 ha).1) (mem_closedBall_self zero_le_one))
  have h := harmonicMeasure_le_pow_add hβ.1 hC₀ hε'.le hK₁0 hK₂0 (min_le_left _ _)
    (min_le_right _ _) (hK₁ Λ hΛ hUp) (hK₂ Λ hΛ hUp) hΛ hS hr12 hr.2 hrδ ((le_div_iff₀ hnR).2 hA1)
    hrx hA hA0 htot
  have hsmall : (C₀ + n * C) / A ≤ ε' :=
    (div_le_iff₀ hA0).2 (((div_le_iff₀ hε').1 hA3).trans_eq (mul_comm _ _))
  refine h.trans (le_trans ?_ (hpow β hβ))
  linarith

end HMD

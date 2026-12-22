/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lagrange functions of perturbed lattices (M05)

If `γ : ℤ → ℝ` is at bounded distance from the lattice `ℤ / D`, there are entire functions of
exponential type `π (D + ε)` that are `1` at `γ 0 = 0`, vanish at the other `γ k`, and decay like
`|x|⁻²`, with constants that do not depend on `γ`.

## Implementation notes

The case `D = 1` is proved first, and `exists_lagrange` follows by scaling. `sin (π z) / (π z)` is
defined as `dslope sin 0 (π z)`; its decay near the origin comes from compactness, not from an
integral representation. The hypothesis `γ 0 = 0` of `exists_lagrange` is not needed: the function
does not depend on `γ 0`.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace DHM

/-- The entire function `sin (π z) / (π z)`. -/
private def csinc (z : ℂ) : ℂ := dslope Complex.sin 0 (Real.pi * z)

/-- `csinc` is an entire function. -/
private lemma differentiable_csinc : Differentiable ℂ csinc := by
  have h : Differentiable ℂ (dslope Complex.sin 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
    exact Complex.differentiable_sin
  exact h.comp (differentiable_id.const_mul _)

/-- The value of `csinc` at the origin. -/
private lemma csinc_zero : csinc 0 = 1 := by
  simp [csinc, dslope_same]

/-- `csinc` away from the origin. -/
private lemma csinc_of_ne {z : ℂ} (hz : z ≠ 0) :
    csinc z = Complex.sin (Real.pi * z) / (Real.pi * z) := by
  have h : (Real.pi : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hz
  rw [csinc, dslope_of_ne _ h, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

/-- `csinc` vanishes at the nonzero integers. -/
private lemma csinc_intCast {k : ℤ} (hk : k ≠ 0) : csinc k = 0 := by
  rw [csinc_of_ne (by exact_mod_cast hk), mul_comm, Complex.sin_int_mul_pi, zero_div]

/-- The imaginary part of `π z`. -/
private lemma abs_im_pi_mul (z : ℂ) : |((Real.pi : ℂ) * z).im| = Real.pi * |z.im| := by
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos Real.pi_pos]

/-- The decay of `csinc`, uniformly in the plane. -/
private lemma exists_norm_csinc_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖csinc z‖ ≤ C * Real.exp (Real.pi * |z.im|) / (1 + ‖z‖) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_csinc.continuous.continuousOn
  refine ⟨max 1 (2 * M), le_max_left _ _, fun z ↦ ?_⟩
  have he : 1 ≤ Real.exp (Real.pi * |z.im|) :=
    Real.one_le_exp (mul_nonneg Real.pi_pos.le (abs_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt ‖z‖ 1 with h | h
  · have hMz := hM z (by simpa using h)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans hMz
    calc ‖csinc z‖ * (1 + ‖z‖) ≤ M * 2 := mul_le_mul hMz (by linarith) (by positivity) hM0
      _ ≤ max 1 (2 * M) * 1 := by rw [mul_one, mul_comm]; exact le_max_right _ _
      _ ≤ max 1 (2 * M) * Real.exp (Real.pi * |z.im|) :=
        mul_le_mul_of_nonneg_left he (le_trans zero_le_one (le_max_left _ _))
  · have hz : z ≠ 0 := norm_pos_iff.1 (lt_trans one_pos h)
    have hpz : 1 + ‖z‖ ≤ Real.pi * ‖z‖ := by
      have := mul_le_mul_of_nonneg_right Real.two_le_pi (norm_nonneg z)
      linarith
    have hs := Complex.norm_sin_le_exp_abs_im (Real.pi * z)
    rw [abs_im_pi_mul] at hs
    have hn : ‖(Real.pi : ℂ) * z‖ = Real.pi * ‖z‖ := by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
    rw [csinc_of_ne hz, norm_div, hn]
    calc ‖Complex.sin (Real.pi * z)‖ / (Real.pi * ‖z‖) * (1 + ‖z‖)
        ≤ ‖Complex.sin (Real.pi * z)‖ / (Real.pi * ‖z‖) * (Real.pi * ‖z‖) :=
          mul_le_mul_of_nonneg_left hpz (by positivity)
      _ = ‖Complex.sin (Real.pi * z)‖ :=
          div_mul_cancel₀ _ (mul_ne_zero Real.pi_ne_zero (by positivity))
      _ ≤ 1 * Real.exp (Real.pi * |z.im|) := by rwa [one_mul]
      _ ≤ max 1 (2 * M) * Real.exp (Real.pi * |z.im|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- `csinc` can be divided by the factors `1 - z / k`. -/
private lemma exists_entire_quotient (F : Finset ℤ) (hF : (0 : ℤ) ∉ F) :
    ∃ R : ℂ → ℂ, Differentiable ℂ R ∧ ∀ z : ℂ, R z * ∏ k ∈ F, (1 - z / k) = csinc z := by
  induction F using Finset.induction_on with
  | empty => exact ⟨csinc, differentiable_csinc, by simp⟩
  | insert a F ha ih =>
    rw [Finset.mem_insert, not_or] at hF
    obtain ⟨R, hR, h⟩ := ih hF.2
    have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast Ne.symm hF.1
    have hprod : ∏ k ∈ F, (1 - (a : ℂ) / k) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun k hk h0 ↦ ha ?_
      have hk0 : (k : ℂ) ≠ 0 := by
        exact_mod_cast fun hk0 : k = 0 ↦ hF.2 (hk0 ▸ hk)
      rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hk0] at h0
      exact (Int.cast_injective h0) ▸ hk
    have hRa : R a = 0 := by
      have := h a
      rw [csinc_intCast (Ne.symm hF.1)] at this
      exact (mul_eq_zero.1 this).resolve_right hprod
    have hd : Differentiable ℂ (dslope R a) := by
      rw [← differentiableOn_univ, differentiableOn_dslope univ_mem, differentiableOn_univ]
      exact hR
    refine ⟨fun z ↦ -a * dslope R a z, hd.const_mul _, fun z ↦ ?_⟩
    have hz : (z - a) * dslope R a z = R z := by
      rw [← smul_eq_mul, sub_smul_dslope, hRa, sub_zero]
    rw [Finset.prod_insert ha, ← h z, ← hz]
    field_simp
    ring

/-- A sum over integers of a function of the absolute value is at most twice the sum over the
natural numbers. -/
private lemma sum_natAbs_le (T : Finset ℤ) (I : Finset ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : ∀ k ∈ T, k.natAbs ∈ I) : ∑ k ∈ T, f k.natAbs ≤ 2 * ∑ n ∈ I, f n := by
  rw [← Finset.sum_fiberwise_of_maps_to' h, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hc : (T.filter fun k ↦ k.natAbs = n).card ≤ 2 := by
    refine (Finset.card_le_card (t := {(n : ℤ), -(n : ℤ)}) fun k hk ↦ ?_).trans Finset.card_le_two
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hf n)

/-- The logarithmic bound of the harmonic sums. -/
private lemma sum_Icc_inv_le (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-- The absolute value of an integer as a real number. -/
private lemma natCast_natAbs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- The sum of `1 / |k|` over the small indices of `sum_le_log`. -/
private lemma sum_inv_abs_le {A : Finset ℤ} {K : ℕ} {z : ℂ} (hK1 : 1 ≤ K)
    (hKle : (K : ℝ) ≤ 2 * ‖z‖ + 1) (hA : ∀ k ∈ A, k ≠ 0 ∧ k.natAbs ≤ K) :
    ∑ k ∈ A, |(k : ℝ)|⁻¹ ≤ 4 + 2 * Real.log (1 + ‖z‖) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  set L := Real.log (1 + ‖z‖)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  have h := sum_natAbs_le A (Finset.Icc 1 K) (f := fun n ↦ (n : ℝ)⁻¹)
    (fun n ↦ by positivity) fun k hk ↦ by
      replace hk := hA k hk
      have := hk.1
      rw [Finset.mem_Icc]
      omega
  simp only [natCast_natAbs] at h
  have hlogK : Real.log K ≤ 1 + L := by
    have : Real.log K ≤ Real.log (2 * (1 + ‖z‖)) := Real.log_le_log hK0 (by linarith)
    rw [Real.log_mul two_ne_zero (by positivity)] at this
    linarith
  linarith [sum_Icc_inv_le K]

/-- The sum of `1 / |k - z|` over the small indices of `sum_le_log`. -/
private lemma sum_inv_norm_sub_le {A : Finset ℤ} {K : ℕ} {z : ℂ}
    (hKle : (K : ℝ) ≤ 2 * ‖z‖ + 1) (hKlt : 2 * ‖z‖ + 1 < K + 1)
    (hz : ∀ k : ℤ, k ≠ 0 → 1 / 2 ≤ ‖z - k‖) (hA : ∀ k ∈ A, k ≠ 0 ∧ k.natAbs ≤ K) :
    ∑ k ∈ A, ‖(k : ℂ) - z‖⁻¹ ≤ 16 + 4 * Real.log (1 + ‖z‖) := by
  set L := Real.log (1 + ‖z‖)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  set m : ℤ := round z.re
  have hmz : |z.re - m| ≤ 1 / 2 := abs_sub_round _
  set w : ℕ → ℝ := fun n ↦ if n = 0 then 2 else 2 * (n : ℝ)⁻¹ with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n ↦ by
    simp only [hw]
    split_ifs <;> positivity
  have hterm : ∀ k ∈ A, ‖(k : ℂ) - z‖⁻¹ ≤ w (k - m).natAbs := by
    intro k hk
    replace hk := hA k hk
    have hhalf : 1 / 2 ≤ ‖(k : ℂ) - z‖ := by
      rw [norm_sub_rev]
      exact hz k (hk.1)
    simp only [hw]
    split_ifs with h0
    · have := inv_anti₀ (by norm_num) hhalf
      simpa using this
    · have : (1 : ℝ) ≤ ((k - m).natAbs : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have hre : |(k : ℝ) - z.re| ≤ ‖(k : ℂ) - z‖ := by
        simpa using Complex.abs_re_le_norm ((k : ℂ) - z)
      have htri : ((k - m).natAbs : ℝ) ≤ |(k : ℝ) - z.re| + |z.re - m| := by
        rw [natCast_natAbs, Int.cast_sub]
        exact abs_sub_le _ _ _
      have hlow : ((k - m).natAbs : ℝ) / 2 ≤ ‖(k : ℂ) - z‖ := by linarith
      refine (inv_anti₀ (by positivity) hlow).trans_eq ?_
      rw [inv_div, div_eq_mul_inv]
  set M : ℕ := 2 * K + 1 with hM
  have hmK : m.natAbs ≤ K + 1 := by
    have : (m.natAbs : ℝ) ≤ K + 1 := by
      rw [natCast_natAbs]
      have h3 := abs_sub_abs_le_abs_sub (m : ℝ) z.re
      rw [abs_sub_comm (m : ℝ)] at h3
      linarith [Complex.abs_re_le_norm z]
    exact_mod_cast this
  have h := sum_natAbs_le (A.image fun k ↦ k - m) (Finset.range (M + 1)) hw0 fun j hj ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
    replace hk := hA k hk
    rw [Finset.mem_range]
    omega
  rw [Finset.sum_image (fun a _ b _ hab ↦ sub_left_injective hab)] at h
  have hsum : ∑ n ∈ Finset.range (M + 1), w n = 2 + 2 * ∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹ := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M), Finset.mul_sum]
    refine congrArg₂ _ (by simp [hw]) (Finset.sum_congr rfl fun n hn ↦ ?_)
    have : n ≠ 0 := by
      rw [Finset.mem_Icc] at hn
      omega
    simp only [hw, ite_eq_right this]
  have hlogM : Real.log M ≤ 2 + L := by
    have hMle : (M : ℝ) ≤ 2 * (2 * (1 + ‖z‖)) := by
      rw [hM]
      push_cast
      linarith
    have := Real.log_le_log (by positivity) hMle
    rw [Real.log_mul two_ne_zero (by positivity),
      Real.log_mul two_ne_zero (by positivity)] at this
    linarith
  linarith [Finset.sum_le_sum hterm, sum_Icc_inv_le M]

/-- The sum over the large indices of `sum_le_log`. -/
private lemma sum_far_le {B : Finset ℤ} {K : ℕ} {z : ℂ} (hK1 : 1 ≤ K)
    (hKlt : 2 * ‖z‖ + 1 < K + 1) (hB : ∀ k ∈ B, K < k.natAbs) :
    ∑ k ∈ B, ‖z‖ / (|(k : ℝ)| * ‖(k : ℂ) - z‖) ≤ 4 := by
  have hz0 := norm_nonneg z
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  set N := B.sup Int.natAbs
  have hterm : ∀ k ∈ B, ‖z‖ / (|(k : ℝ)| * ‖(k : ℂ) - z‖)
      ≤ 2 * ‖z‖ * ((k.natAbs : ℝ) ^ 2)⁻¹ := by
    intro k hk
    replace hk := hB k hk
    have hkK : (K : ℝ) + 1 ≤ |(k : ℝ)| := by
      rw [← natCast_natAbs]
      exact_mod_cast hk
    have ha : 0 < |(k : ℝ)| := by linarith
    have hb : |(k : ℝ)| / 2 ≤ ‖(k : ℂ) - z‖ := by
      have := norm_sub_norm_le (k : ℂ) z
      rw [Complex.norm_intCast] at this
      linarith
    rw [natCast_natAbs]
    calc ‖z‖ / (|(k : ℝ)| * ‖(k : ℂ) - z‖) ≤ ‖z‖ / (|(k : ℝ)| * (|(k : ℝ)| / 2)) :=
          div_le_div_of_nonneg_left hz0 (by positivity) (mul_le_mul_of_nonneg_left hb ha.le)
      _ = 2 * ‖z‖ * (|(k : ℝ)| ^ 2)⁻¹ := by
          field_simp
  have h := sum_natAbs_le B (Finset.Ioc K (max K N)) (f := fun n ↦ ((n : ℝ) ^ 2)⁻¹)
    (fun n ↦ by positivity) fun k hk ↦ by
      have h3 : k.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) hk
      replace hk := hB k hk
      rw [Finset.mem_Ioc]
      omega
  have h4 := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : K ≠ 0) (le_max_left K N)
  have h5 : ∑ k ∈ B, ((k.natAbs : ℝ) ^ 2)⁻¹ ≤ 2 * (K : ℝ)⁻¹ := by
    have : (0 : ℝ) ≤ ((max K N : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have h6 : ‖z‖ * (K : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hK0]
    linarith
  have h7 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at h7
  have h8 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * ‖z‖)
  linarith

/-- The logarithmic bound of the sum which controls the Lagrange product. -/
private lemma sum_le_log (F : Finset ℤ) (hF : (0 : ℤ) ∉ F) (z : ℂ)
    (hz : ∀ k : ℤ, k ≠ 0 → 1 / 2 ≤ ‖z - k‖) :
    ∑ k ∈ F, ‖z‖ / (|(k : ℝ)| * ‖(k : ℂ) - z‖) ≤ 24 + 6 * Real.log (1 + ‖z‖) := by
  set K : ℕ := ⌊2 * ‖z‖ + 1⌋₊
  have hz0 := norm_nonneg z
  have hKle : (K : ℝ) ≤ 2 * ‖z‖ + 1 := Nat.floor_le (by positivity)
  have hKlt : 2 * ‖z‖ + 1 < K + 1 := Nat.lt_floor_add_one _
  have hK1 : 1 ≤ K := Nat.le_floor (by push_cast; linarith)
  set A := F.filter fun k ↦ k.natAbs ≤ K
  set B := F.filter fun k ↦ ¬k.natAbs ≤ K
  have hA : ∀ k ∈ A, k ≠ 0 ∧ k.natAbs ≤ K := fun k hk ↦
    ⟨fun h ↦ hF (h ▸ (Finset.mem_filter.1 hk).1), (Finset.mem_filter.1 hk).2⟩
  have hB : ∀ k ∈ B, K < k.natAbs := fun k hk ↦ Nat.lt_of_not_le (Finset.mem_filter.1 hk).2
  have hAsum : ∀ k ∈ A,
      ‖z‖ / (|(k : ℝ)| * ‖(k : ℂ) - z‖) ≤ |(k : ℝ)|⁻¹ + ‖(k : ℂ) - z‖⁻¹ := by
    intro k hk
    have hk0 := (hA k hk).1
    have ha : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk0)
    have hb : 0 < ‖(k : ℂ) - z‖ := by
      rw [norm_sub_rev]
      exact lt_of_lt_of_le (by norm_num) (hz k hk0)
    rw [inv_add_inv ha.ne' hb.ne']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := norm_sub_le (k : ℂ) ((k : ℂ) - z)
    rw [sub_sub_cancel, Complex.norm_intCast] at this
    linarith
  have h := Finset.sum_le_sum hAsum
  rw [Finset.sum_add_distrib] at h
  rw [← Finset.sum_filter_add_sum_filter_not F (fun k ↦ k.natAbs ≤ K)]
  linarith [sum_inv_abs_le hK1 hKle hA, sum_inv_norm_sub_le hKle hKlt hz hA,
    sum_far_le hK1 hKlt hB]

/-- A lower bound for the points of a perturbed lattice. -/
private lemma min_mul_abs_le {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) {γ : ℤ → ℝ}
    (hγL : ∀ k, |γ k - k| ≤ L) (hγδ : ∀ k, k ≠ 0 → δ ≤ |γ k|) {k : ℤ} (hk : k ≠ 0) :
    min (1 / 2) (δ / (2 * L + 1)) * |(k : ℝ)| ≤ |γ k| := by
  have hk0 := abs_nonneg (k : ℝ)
  rcases le_or_gt (2 * L) |(k : ℝ)| with h | h
  · have h1 := abs_sub_abs_le_abs_sub (k : ℝ) (γ k)
    rw [abs_sub_comm (k : ℝ)] at h1
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (δ / (2 * L + 1))) hk0
    linarith [hγL k]
  · refine le_trans ?_ (hγδ k hk)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hk0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hδ.le

/-- The maximum principle: a bound away from the nonzero integers extends to the whole plane. -/
private lemma norm_le_of_away {G : ℂ → ℂ} (hG : Differentiable ℂ G) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (h : ∀ w : ℂ, (∀ k : ℤ, k ≠ 0 → 1 / 2 ≤ ‖w - k‖) →
      ‖G w‖ ≤ C * Real.exp (Real.pi * |w.im|) * (1 + ‖w‖) ^ n) (z : ℂ) :
    ‖G z‖ ≤ C * Real.exp Real.pi * 2 ^ n * Real.exp (Real.pi * |z.im|) * (1 + ‖z‖) ^ n := by
  have hbig : ∀ w : ℂ, ‖w‖ ≤ ‖z‖ + 1 → |w.im| ≤ |z.im| + 1 →
      C * Real.exp (Real.pi * |w.im|) * (1 + ‖w‖) ^ n
        ≤ C * Real.exp Real.pi * 2 ^ n * Real.exp (Real.pi * |z.im|) * (1 + ‖z‖) ^ n := by
    intro w hw1 hw2
    have he : Real.exp (Real.pi * |w.im|) ≤ Real.exp Real.pi * Real.exp (Real.pi * |z.im|) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hw2 Real.pi_pos.le
      linarith
    have hp : (1 + ‖w‖) ^ n ≤ 2 ^ n * (1 + ‖z‖) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) n
    calc C * Real.exp (Real.pi * |w.im|) * (1 + ‖w‖) ^ n
        ≤ C * (Real.exp Real.pi * Real.exp (Real.pi * |z.im|)) * (2 ^ n * (1 + ‖z‖) ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he hC) hp (by positivity) (by positivity)
      _ = _ := by ring
  by_cases hz : ∀ k : ℤ, k ≠ 0 → 1 / 2 ≤ ‖z - k‖
  · exact (h z hz).trans (hbig z (by linarith) (by linarith))
  push Not at hz
  obtain ⟨k₀, -, hk₀⟩ := hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (k₀ : ℂ) (1 / 2))
    Metric.isBounded_ball hG.diffContOnCl (fun w hw ↦ ?_) (subset_closure ?_)
  · rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm] at hw
    have hwz : ‖w - z‖ ≤ 1 := by
      have := norm_sub_le_norm_sub_add_norm_sub w k₀ z
      rw [norm_sub_rev (k₀ : ℂ)] at this
      linarith
    refine (h w fun k _ ↦ ?_).trans (hbig w ?_ ?_)
    · rcases eq_or_ne k k₀ with rfl | hne
      · rw [hw]
      have h1 : (1 : ℝ) ≤ ‖(k₀ : ℂ) - k‖ := by
        rw [← Int.cast_sub, Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne.symm)
      have := norm_sub_le_norm_sub_add_norm_sub (k₀ : ℂ) w k
      rw [norm_sub_rev (k₀ : ℂ) w] at this
      linarith
    · linarith [norm_le_norm_add_norm_sub' w z]
    · have h1 := (Complex.abs_im_le_norm (w - z)).trans hwz
      rw [Complex.sub_im] at h1
      linarith [abs_sub_abs_le_abs_sub w.im z.im]
  · rwa [mem_ball_iff_norm]

/-- One factor of the Lagrange product, compared with the factor of the lattice. -/
private lemma norm_factor_div_le {L c x : ℝ} {k : ℤ} {w : ℂ} (hL : 0 ≤ L) (hc : 0 < c)
    (hk : k ≠ 0) (hx : |x - k| ≤ L) (hlow : c * |(k : ℝ)| ≤ |x|) (hw : 1 / 2 ≤ ‖w - k‖) :
    1 - w / (k : ℂ) ≠ 0 ∧ ‖(1 - w / x) / (1 - w / k)‖
      ≤ Real.exp (L / c * (‖w‖ / (|(k : ℝ)| * ‖(k : ℂ) - w‖))) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hk1 : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  have hkw0 : 0 < ‖(k : ℂ) - w‖ := by
    rw [norm_sub_rev]
    exact lt_of_lt_of_le (by norm_num) hw
  have hkw : (k : ℂ) - w ≠ 0 := norm_pos_iff.1 hkw0
  have hx0 : (x : ℂ) ≠ 0 := by
    exact_mod_cast abs_pos.1 ((mul_pos hc hk1).trans_le hlow)
  have hfac : 1 - w / (k : ℂ) ≠ 0 := by
    rw [one_sub_div hk0]
    exact div_ne_zero hkw hk0
  refine ⟨hfac, ?_⟩
  have heq : (1 - w / x) / (1 - w / k) = 1 + w * ((x - k : ℝ) : ℂ) / (x * (k - w)) := by
    rw [div_eq_iff hfac]
    push_cast
    field_simp
    ring
  rw [heq]
  refine le_trans ?_ ((add_comm _ _).trans_le (Real.add_one_le_exp _))
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  refine add_le_add le_rfl ?_
  calc ‖w‖ * |x - k| / (|x| * ‖(k : ℂ) - w‖)
      ≤ ‖w‖ * L / (c * |(k : ℝ)| * ‖(k : ℂ) - w‖) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          (by positivity) (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))
    _ = L / c * (‖w‖ / (|(k : ℝ)| * ‖(k : ℂ) - w‖)) := by field_simp

/-- The bound of the Lagrange product, away from the nonzero integers. -/
private lemma norm_prod_mul_quotient_le {Cs L c : ℝ} (hCs0 : 0 < Cs)
    (hCs : ∀ z : ℂ, ‖csinc z‖ ≤ Cs * Real.exp (Real.pi * |z.im|) / (1 + ‖z‖)) (hL : 0 ≤ L)
    (hc : 0 < c) {F : Finset ℤ} (hF : (0 : ℤ) ∉ F) {R : ℂ → ℂ}
    (hR : ∀ z : ℂ, R z * ∏ k ∈ F, (1 - z / k) = csinc z) {γ : ℤ → ℝ}
    (hγL : ∀ k, |γ k - k| ≤ L) (hlow : ∀ k : ℤ, k ≠ 0 → c * |(k : ℝ)| ≤ |γ k|) {w : ℂ}
    (hw : ∀ k : ℤ, k ≠ 0 → 1 / 2 ≤ ‖w - k‖) :
    ‖(∏ k ∈ F, (1 - w / γ k)) * R w‖ ≤ Cs * Real.exp (24 * (L / c)) *
      Real.exp (Real.pi * |w.im|) * (1 + ‖w‖) ^ ⌈6 * (L / c)⌉₊ := by
  have hfac := fun k (hk : k ∈ F) ↦ have hk0 : k ≠ 0 := fun h ↦ hF (h ▸ hk)
    norm_factor_div_le hL hc hk0 (hγL k) (hlow k hk0) (hw k hk0)
  have hprod : ∏ k ∈ F, (1 - w / (k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k hk ↦ (hfac k hk).1
  have hGw : (∏ k ∈ F, (1 - w / γ k)) * R w
      = csinc w * ∏ k ∈ F, (1 - w / γ k) / (1 - w / k) := by
    rw [Finset.prod_div_distrib, ← hR w, mul_div_assoc', eq_div_iff hprod]
    ring
  have hP : ‖∏ k ∈ F, (1 - w / γ k) / (1 - w / k)‖
      ≤ Real.exp (24 * (L / c)) * (1 + ‖w‖) ^ ⌈6 * (L / c)⌉₊ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ (hfac k hk).2).trans ?_
    rw [← Real.exp_sum, ← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left (sum_le_log F hF w hw) (div_nonneg hL hc.le)
    have hlog : 0 ≤ Real.log (1 + ‖w‖) := Real.log_nonneg (by linarith [norm_nonneg w])
    have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil (6 * (L / c))) hlog
    rw [← Real.exp_log (by positivity : 0 < 1 + ‖w‖), ← Real.exp_natCast_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hs : ‖csinc w‖ ≤ Cs * Real.exp (Real.pi * |w.im|) :=
    (hCs w).trans (div_le_self (by positivity) (by linarith [norm_nonneg w]))
  rw [hGw, norm_mul]
  refine (mul_le_mul hs hP (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

/-- The decay of a dilation of `csinc`. -/
private lemma norm_csinc_mul_le {Cs t : ℝ} (hCs0 : 0 < Cs) (ht : 0 < t)
    (hCs : ∀ z : ℂ, ‖csinc z‖ ≤ Cs * Real.exp (Real.pi * |z.im|) / (1 + ‖z‖)) (z : ℂ) :
    ‖csinc ((t : ℂ) * z)‖ ≤ Cs / min 1 t * Real.exp (Real.pi * t * |z.im|) / (1 + ‖z‖) := by
  have h := hCs ((t : ℂ) * z)
  rw [norm_mul, Complex.norm_of_nonneg ht.le, Complex.im_ofReal_mul, abs_mul,
    abs_of_pos ht, ← mul_assoc Real.pi] at h
  have hmz : min 1 t * (1 + ‖z‖) ≤ 1 + t * ‖z‖ := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg z))
  refine h.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hmz).trans_eq ?_)
  field_simp

/-- `exists_lagrange` in the case of density one. -/
private theorem exists_lagrange_one (L : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℤ → ℝ, (∀ k, |γ k - k| ≤ L) → (∀ k, k ≠ 0 → δ ≤ |γ k|) →
      ∀ N : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧
        (∀ k : ℤ, k ≠ 0 → |k| ≤ N → g (γ k) = 0) ∧
        ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * (1 + ε) * |z.im|) / (1 + ‖z‖) ^ 2 := by
  obtain ⟨Cs, hCs1, hCs⟩ := exists_norm_csinc_le
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hCs1
  set L' := max L 0
  set c := min (1 / 2) (δ / (2 * L' + 1))
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hc0 : 0 < c := lt_min (by norm_num) (by positivity)
  set n₀ := ⌈6 * (L' / c)⌉₊
  set n := n₀ + 2 with hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hεn : 0 < ε / n := by positivity
  set m := min 1 (ε / n)
  have hm0 : 0 < m := lt_min one_pos hεn
  set C₃ := Cs * Real.exp (24 * (L' / c))
  refine ⟨C₃ * Real.exp Real.pi * 2 ^ n₀ * (Cs / m) ^ n, by positivity, fun γ hγL hγδ N ↦ ?_⟩
  replace hγL : ∀ k, |γ k - k| ≤ L' := fun k ↦ (hγL k).trans (le_max_left _ _)
  set F := (Finset.Icc (-(N : ℤ)) N).erase 0
  have hF : (0 : ℤ) ∉ F := Finset.notMem_erase _ _
  obtain ⟨R, hR, hRprod⟩ := exists_entire_quotient F hF
  set G : ℂ → ℂ := fun z ↦ (∏ k ∈ F, (1 - z / γ k)) * R z with hG
  have hGd : Differentiable ℂ G := by
    refine Differentiable.mul ?_ hR
    exact Differentiable.fun_finsetProd fun k _ ↦
      (differentiable_const _).sub (differentiable_id.div_const _)
  have hGall : ∀ z, ‖G z‖ ≤ C₃ * Real.exp Real.pi * 2 ^ n₀ * Real.exp (Real.pi * |z.im|) *
      (1 + ‖z‖) ^ n₀ := norm_le_of_away hGd (by positivity) fun w hw ↦
    norm_prod_mul_quotient_le hCs0 hCs hL'0 hc0 hF hRprod hγL
      (fun k hk ↦ min_mul_abs_le hL'0 hδ hγL hγδ hk) hw
  set S : ℂ → ℂ := fun z ↦ csinc (((ε / n : ℝ) : ℂ) * z) with hS
  refine ⟨fun z ↦ G z * S z ^ n, ?_, ?_, ?_, ?_⟩
  · exact hGd.mul ((differentiable_csinc.comp (differentiable_id.const_mul _)).pow n)
  · have hR0 : R 0 = 1 := by simpa [csinc_zero] using hRprod 0
    simp [hG, hS, hR0, csinc_zero]
  · intro k hk hkN
    have hkF : k ∈ F := Finset.mem_erase.2 ⟨hk, Finset.mem_Icc.2 (abs_le.1 hkN)⟩
    have hγk : (γ k : ℂ) ≠ 0 := by
      exact_mod_cast abs_pos.1 (lt_of_lt_of_le hδ (hγδ k hk))
    have : ∏ j ∈ F, (1 - (γ k : ℂ) / γ j) = 0 :=
      Finset.prod_eq_zero hkF (by rw [div_self hγk, sub_self])
    simp [hG, this]
  · intro z
    have hSz : ‖S z‖ ≤ Cs / m * Real.exp (Real.pi * (ε / n) * |z.im|) / (1 + ‖z‖) :=
      norm_csinc_mul_le hCs0 hεn hCs z
    have hexp : Real.exp (Real.pi * (ε / n) * |z.im|) ^ n
        = Real.exp (Real.pi * ε * |z.im|) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp
    have hexp2 : Real.exp (Real.pi * (1 + ε) * |z.im|)
        = Real.exp (Real.pi * |z.im|) * Real.exp (Real.pi * ε * |z.im|) := by
      rw [← Real.exp_add]
      ring_nf
    rw [norm_mul, norm_pow]
    refine (mul_le_mul (hGall z) (pow_le_pow_left₀ (norm_nonneg _) hSz n) (by positivity)
      (by positivity)).trans_eq ?_
    rw [div_pow, mul_pow, hexp, hexp2, hn, pow_add (1 + ‖z‖)]
    field_simp

/-- The Lagrange function of a finite part of a perturbed lattice. The constant depends only on `D`,
`L`, `δ` and `ε`. -/
theorem exists_lagrange {D L δ ε : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℤ → ℝ, γ 0 = 0 → (∀ k, |γ k - k / D| ≤ L) → (∀ k, k ≠ 0 → δ ≤ |γ k|) →
      ∀ N : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧
        (∀ k : ℤ, k ≠ 0 → |k| ≤ N → g (γ k) = 0) ∧
        ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * (D + ε) * |z.im|) / (1 + ‖z‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_lagrange_one (D * L) (δ := D * δ) (ε := ε / D)
    (by positivity) (by positivity)
  set m := min 1 D
  have hm0 : 0 < m := lt_min one_pos hD
  refine ⟨C / m ^ 2, by positivity, fun γ _ hγL hγδ N ↦ ?_⟩
  obtain ⟨g, hg, hg0, hgγ, hgb⟩ := h (fun k ↦ D * γ k)
    (fun k ↦ by
      have : D * γ k - k = D * (γ k - k / D) := by field_simp
      rw [this, abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left (hγL k) hD.le)
    (fun k hk ↦ by
      rw [abs_mul, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left (hγδ k hk) hD.le) N
  refine ⟨fun z ↦ g (D * z), hg.comp (differentiable_id.const_mul _), by simpa using hg0,
    fun k hk hkN ↦ by simpa using hgγ k hk hkN, fun z ↦ ?_⟩
  have hz0 := norm_nonneg z
  have hb := hgb (D * z)
  have hexp : Real.pi * (1 + ε / D) * |((D : ℂ) * z).im| = Real.pi * (D + ε) * |z.im| := by
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hD]
    field_simp
  rw [hexp, norm_mul, Complex.norm_of_nonneg hD.le] at hb
  have hmz : m * (1 + ‖z‖) ≤ 1 + D * ‖z‖ := by
    rw [mul_add, mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hz0)
  refine hb.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hmz 2)).trans_eq ?_)
  field_simp

end DHM

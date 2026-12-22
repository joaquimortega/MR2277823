/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.HilbertLemmas
public import DensitiesHarmonicMeasure.Lagrange
public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener

/-!
# Interpolation in the Paley–Wiener space: Theorem 2.3 (M06)

## Implementation notes

The proofs are those of the blueprint. The tail of `∑ |k - u|⁻²` is bounded by a telescoping
sum. In the necessary condition, the separation of `Λ` is only used to know that `Λ` has finitely
many points in an interval (it also follows from interpolation).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DHM

variable {Λ : Set ℝ} {τ : ℝ}

/-- A separated set is countable and has finitely many points in bounded intervals: the map
`a ↦ ⌊a / δ⌋` is injective on it. -/
private theorem injOn_floor_div (hΛ : IsSeparatedReal Λ) :
    ∃ δ : ℝ, 0 < δ ∧ InjOn (fun a : ℝ ↦ ⌊a / δ⌋) Λ := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  refine ⟨δ, hδ, fun a ha b hb hab ↦ ?_⟩
  by_contra hne
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
  rw [div_sub_div_same, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
  exact absurd (hsep a ha b hb hne) (not_le.2 h1)

private theorem finite_inter_Ioo_of_separated (hΛ : IsSeparatedReal Λ) (x y : ℝ) :
    (Λ ∩ Ioo x y).Finite := by
  obtain ⟨δ, hδ, hinj⟩ := injOn_floor_div hΛ
  refine Finite.of_finite_image ((finite_Icc ⌊x / δ⌋ ⌊y / δ⌋).subset ?_)
    (hinj.mono inter_subset_left)
  rintro _ ⟨a, ⟨-, h1, h2⟩, rfl⟩
  exact ⟨Int.floor_le_floor (by gcongr), Int.floor_le_floor (by gcongr)⟩

/-- The weight `(1 + |x|)⁻²` summed over the translates by a separated set is bounded. -/
private theorem exists_sum_weight_le (hΛ : IsSeparatedReal Λ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : ℝ) (S : Finset ℝ), ↑S ⊆ Λ →
      ∑ b ∈ S, ((1 + |x - b|) ^ 2)⁻¹ ≤ B := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set δ := min δ₀ 1
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set w : ℝ → ℝ := fun y ↦ ((1 + |y|) ^ 2)⁻¹ with hw
  have hwint : Integrable w := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    refine h.congr (.of_forall fun y ↦ ?_)
    simp only [hw, Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by positivity
  refine ⟨9 / (4 * δ) * ∫ y, w y, mul_nonneg (by positivity) (integral_nonneg hw0),
    fun x S hS ↦ ?_⟩
  set J : ℝ → Set ℝ := fun b ↦ Ioo (b - δ / 2) (b + δ / 2) with hJ
  have hwx : Integrable fun y ↦ w (x - y) := hwint.comp_sub_left x
  have hb : ∀ b : ℝ, w (x - b) ≤ 9 / (4 * δ) * ∫ y in J b, w (x - y) := by
    intro b
    have h1 : ∀ y ∈ J b, 4 / 9 * w (x - b) ≤ w (x - y) := by
      intro y hy
      have h2 : |x - y| ≤ |x - b| + 1 / 2 := by
        refine (abs_sub_le x b y).trans ?_
        gcongr
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2]
      have h3 : 1 + |x - y| ≤ 3 / 2 * (1 + |x - b|) := by linarith [abs_nonneg (x - b)]
      have h4 := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 2)
      refine le_of_eq_of_le ?_ h4
      simp only [hw]
      rw [mul_pow, mul_inv]
      norm_num
    have h5 := setIntegral_ge_of_const_le_real (s := J b) (μ := volume) measurableSet_Ioo
      (by simp [hJ]) h1 hwx.integrableOn
    have h6 : volume.real (J b) = δ := by
      rw [hJ, Real.volume_real_Ioo_of_le (by linarith)]
      ring
    rw [h6] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hdisj : (S : Set ℝ).Pairwise (Function.onFun Disjoint J) := by
    intro a ha b hb' hab
    have h2 := hsep a (hS ha) b (hS hb') hab
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    have : |a - b| < δ := by
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
    linarith [min_le_left δ₀ 1]
  calc ∑ b ∈ S, w (x - b) ≤ ∑ b ∈ S, 9 / (4 * δ) * ∫ y in J b, w (x - y) :=
        Finset.sum_le_sum fun b _ ↦ hb b
    _ = 9 / (4 * δ) * ∫ y in ⋃ b ∈ S, J b, w (x - y) := by
      rw [← Finset.mul_sum, integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioo) hdisj
        fun _ _ ↦ hwx.integrableOn]
    _ ≤ 9 / (4 * δ) * ∫ y, w y := by
      gcongr
      refine (setIntegral_le_integral hwx (.of_forall fun y ↦ hw0 _)).trans_eq ?_
      exact integral_sub_left_eq_self w volume x

/-- The finite interpolation problems have solutions with uniformly controlled norms. -/
private theorem exists_finite_interpolation (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ → ℂ) (S : Finset ℝ), ↑S ⊆ Λ → ∃ f : ℂ → ℂ, MemPW τ f ∧
      (∀ a ∈ S, f a = v a) ∧
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (K * ∑ a ∈ S, ‖v a‖ ^ 2) := by
  classical
  obtain ⟨c, hcΛ, hcτ⟩ := exists_between h
  have hc : c ≠ ∞ := hcτ.ne_top
  set D := c.toReal with hD
  have hDτ : D < τ := (ENNReal.lt_ofReal_iff_toReal_lt hc).1 hcτ
  have hD0 : 0 < D := ENNReal.toReal_pos (bot_le.trans_lt hcΛ).ne' hc
  obtain ⟨L, δ, -, hδ, henum⟩ := exists_enumeration_of_bnUpperDensity_lt (D := D) hΛ
    (by rwa [hD, ENNReal.ofReal_toReal hc])
  obtain ⟨C, hC, hlag⟩ := exists_lagrange (L := L) hD0 hδ (sub_pos.2 hDτ)
  obtain ⟨B, hB, hBS⟩ := exists_sum_weight_le hΛ
  set w : ℝ → ℝ := fun y ↦ ((1 + |y|) ^ 2)⁻¹ with hw
  have hwint : Integrable w := by
    have h' := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    refine h'.congr (.of_forall fun y ↦ ?_)
    simp only [hw, Real.norm_eq_abs]
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  have hw0 : ∀ y, 0 ≤ w y := fun y ↦ by positivity
  set I : ℝ := ∫ y, w y
  have hI0 : 0 ≤ I := integral_nonneg hw0
  refine ⟨C ^ 2 * B * I, mul_nonneg (by positivity) hI0, fun v S hS ↦ ?_⟩
  have hγ : ∀ b : ℝ, ∃ γ : ℤ → ℝ, b ∈ Λ → γ 0 = 0 ∧ (∀ k, |γ k - k / D| ≤ L) ∧
      (∀ k, k ≠ 0 → δ ≤ |γ k|) ∧ ∀ a ∈ Λ, a ≠ b → ∃ k, k ≠ 0 ∧ γ k = a - b := by
    intro b
    by_cases hb : b ∈ Λ
    · obtain ⟨γ, hγ⟩ := henum b hb
      exact ⟨γ, fun _ ↦ hγ⟩
    · exact ⟨0, fun h' ↦ absurd h' hb⟩
  choose γ hγ using hγ
  have hidx : ∀ p : ℝ × ℝ, ∃ k : ℤ, p.1 ∈ Λ → p.2 ∈ Λ → p.2 ≠ p.1 →
      k ≠ 0 ∧ γ p.1 k = p.2 - p.1 := by
    intro p
    by_cases hp : p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ p.2 ≠ p.1
    · obtain ⟨k, hk⟩ := (hγ p.1 hp.1).2.2.2 p.2 hp.2.1 hp.2.2
      exact ⟨k, fun _ _ _ ↦ hk⟩
    · exact ⟨0, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hp⟩
  choose idx hidx using hidx
  set N : ℕ := (S ×ˢ S).sup fun p ↦ (idx p).natAbs
  have hg : ∀ b : ℝ, ∃ g : ℂ → ℂ, b ∈ Λ → Differentiable ℂ g ∧ g 0 = 1 ∧
      (∀ k : ℤ, k ≠ 0 → |k| ≤ N → g (γ b k) = 0) ∧
      ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * (D + (τ - D)) * |z.im|) / (1 + ‖z‖) ^ 2 := by
    intro b
    by_cases hb : b ∈ Λ
    · obtain ⟨g, hg⟩ := hlag (γ b) (hγ b hb).1 (hγ b hb).2.1 (hγ b hb).2.2.1 N
      exact ⟨g, fun _ ↦ hg⟩
    · exact ⟨0, fun h' ↦ absurd h' hb⟩
  choose g hg using hg
  simp only [add_sub_cancel] at hg
  set f : ℂ → ℂ := fun z ↦ ∑ b ∈ S, v b * g b (z - b) with hf
  have hfd : Differentiable ℂ f := by
    refine Differentiable.fun_sum fun b hb ↦ ?_
    exact ((hg b (hS hb)).1.comp (differentiable_id.sub_const _)).const_mul _
  have hfb : ∀ z : ℂ, ‖f z‖ ≤ (∑ b ∈ S, ‖v b‖ * C) * Real.exp (Real.pi * τ * |z.im|) := by
    intro z
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b hb ↦ ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hg b (hS hb)).2.2.2 (z - b)).trans ?_) (norm_nonneg _)
    rw [sub_im, ofReal_im, sub_zero]
    exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hfR : ∀ x : ℝ, ‖f x‖ ^ 2 ≤ C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * w (x - b) := by
    intro x
    have h1 : ‖f x‖ ≤ C * ∑ b ∈ S, ‖v b‖ * w (x - b) := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun b hb ↦ ?_
      rw [norm_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (((hg b (hS hb)).2.2.2 (x - b)).trans_eq ?_) (norm_nonneg _)
      rw [← ofReal_sub, ofReal_im, norm_real, Real.norm_eq_abs, abs_zero, mul_zero,
        Real.exp_zero, mul_one, div_eq_mul_inv]
    have h2 : (∑ b ∈ S, ‖v b‖ * w (x - b)) ^ 2
        ≤ (∑ b ∈ S, w (x - b)) * ∑ b ∈ S, ‖v b‖ ^ 2 * w (x - b) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun b _ ↦ hw0 _)
        (fun b _ ↦ mul_nonneg (sq_nonneg _) (hw0 _)) fun b _ ↦ le_of_eq ?_
      ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (hBS x S hS)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) (hw0 _))
  have hint : Integrable fun x : ℝ ↦ C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * w (x - b) :=
    (integrable_finsetSum _ fun b _ ↦ (hwint.comp_sub_right b).const_mul _).const_mul _
  have hIeq : ∫ x : ℝ, C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * w (x - b)
      = C ^ 2 * B * I * ∑ a ∈ S, ‖v a‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun b _ ↦ (hwint.comp_sub_right b).const_mul _,
      mul_assoc (C ^ 2 * B), Finset.mul_sum S _ I]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_sub_right_eq_self w b, mul_comm]
  have hfint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 * B * I * ∑ a ∈ S, ‖v a‖ ^ 2) := by
    rw [← hIeq, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) (hw0 _)))]
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfR x)
  refine ⟨f, ⟨hfd, ⟨_, hfb⟩, ?_⟩, fun a ha ↦ ?_, hfint⟩
  · have hcont : Continuous fun x : ℝ ↦ f x := hfd.continuous.comp continuous_ofReal
    refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (two_ne_zero) ENNReal.ofNat_ne_top
      hcont.aestronglyMeasurable).2 ?_
    simpa using hfint.trans_lt ENNReal.ofReal_lt_top
  · simp only [hf]
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [sub_self, (hg a (hS ha)).2.1, mul_one]
    · intro b hb hba
      obtain ⟨hk0, hk⟩ := hidx (b, a) (hS hb) (hS ha) hba.symm
      have hkN : |idx (b, a)| ≤ N := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast Finset.le_sup (f := fun p ↦ (idx p).natAbs) (Finset.mk_mem_product hb ha)
      have h0 := (hg b (hS hb)).2.2.1 _ hk0 hkN
      rw [hk, ofReal_sub] at h0
      rw [h0, mul_zero]

/-- The sum of `|k - u|⁻²` over the integers `k ≥ u + M` is at most `2 / M`. -/
private theorem sum_inv_sq_le_of_le {u M : ℝ} (hM : 1 ≤ M) (T : Finset ℤ)
    (hT : ∀ k ∈ T, u + M ≤ k) : ∑ k ∈ T, (((k : ℝ) - u) ^ 2)⁻¹ ≤ 2 / M := by
  set m : ℤ := ⌈u + M⌉ with hm
  set n : ℤ → ℕ := fun k ↦ (k - m).toNat with hn
  have hmk : ∀ k ∈ T, m ≤ k := fun k hk ↦ Int.ceil_le.2 (hT k hk)
  have hinj : InjOn n T := by
    intro a ha b hb hab
    have h1 := hmk a ha
    have h2 := hmk b hb
    simp only [hn] at hab
    lia
  have hterm : ∀ k ∈ T, (((k : ℝ) - u) ^ 2)⁻¹ ≤ ((M + n k) ^ 2)⁻¹ := by
    intro k hk
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    have h1 : ((n k : ℕ) : ℝ) = (k : ℝ) - m := by
      have h2 : ((n k : ℕ) : ℤ) = k - m := Int.toNat_of_nonneg (sub_nonneg.2 (hmk k hk))
      exact_mod_cast h2
    have := Int.le_ceil (u + M)
    rw [← hm] at this
    linarith
  set t : ℕ → ℝ := fun j ↦ (M + j - 1 / 2)⁻¹ with ht
  have htel : ∀ j : ℕ, ((M + j) ^ 2)⁻¹ ≤ t j - t (j + 1) := by
    intro j
    have h1 : 0 < M + j - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 0 < M + j + 1 / 2 := by linarith
    have h3 : t j - t (j + 1) = ((M + j - 1 / 2) * (M + j + 1 / 2))⁻¹ := by
      have h4 : M + ((j + 1 : ℕ) : ℝ) - 1 / 2 = M + j + 1 / 2 := by
        push_cast
        ring
      simp only [ht, h4]
      rw [inv_sub_inv h1.ne' h2.ne', div_eq_mul_inv]
      ring
    rw [h3]
    refine inv_anti₀ (mul_pos h1 h2) ?_
    nlinarith
  set N := T.sup n + 1
  calc ∑ k ∈ T, (((k : ℝ) - u) ^ 2)⁻¹ ≤ ∑ k ∈ T, ((M + n k) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = ∑ j ∈ T.image n, ((M + j) ^ 2)⁻¹ :=
      (Finset.sum_image (f := fun j : ℕ ↦ ((M + j) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ j ∈ Finset.range N, ((M + j) ^ 2)⁻¹ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun _ _ _ ↦ by positivity
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hk))
    _ ≤ ∑ j ∈ Finset.range N, (t j - t (j + 1)) := Finset.sum_le_sum fun j _ ↦ htel j
    _ = t 0 - t N := Finset.sum_range_sub' t N
    _ ≤ 2 / M := by
      have h1 : 0 ≤ t N := by
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        exact inv_nonneg.2 (by linarith)
      have h2 : t 0 ≤ 2 / M := by
        simp only [ht, Nat.cast_zero, add_zero]
        rw [show (2 : ℝ) / M = (M / 2)⁻¹ by rw [inv_div]]
        exact inv_anti₀ (by positivity) (by linarith)
      linarith

/-- The sum of `|k - u|⁻²` over the integers with `|k - u| ≥ M` is at most `4 / M`. -/
private theorem sum_inv_sq_le {u M : ℝ} (hM : 1 ≤ M) (T : Finset ℤ)
    (hT : ∀ k ∈ T, M ≤ |(k : ℝ) - u|) : ∑ k ∈ T, (((k : ℝ) - u) ^ 2)⁻¹ ≤ 4 / M := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun k : ℤ ↦ u + M ≤ k)]
  have h1 := sum_inv_sq_le_of_le (u := u) hM (T.filter fun k : ℤ ↦ u + M ≤ k)
    fun k hk ↦ (Finset.mem_filter.1 hk).2
  have h2 : ∑ k ∈ T.filter (fun k : ℤ ↦ ¬u + M ≤ k), (((k : ℝ) - u) ^ 2)⁻¹ ≤ 2 / M := by
    have h3 := sum_inv_sq_le_of_le (u := -u) hM
      ((T.filter fun k : ℤ ↦ ¬u + M ≤ k).image Neg.neg) fun k hk ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      rw [Finset.mem_filter] at hj
      have h4 := hT j hj.1
      rcases le_abs.1 h4 with h5 | h5
      · exact absurd (by linarith) hj.2
      · push_cast
        linarith
    rw [Finset.sum_image neg_injective.injOn] at h3
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ ↦ ?_) h3
    push_cast
    ring
  calc _ ≤ 2 / M + 2 / M := add_le_add h1 h2
    _ = 4 / M := by ring

/-- The evaluation vectors at two different real points are almost orthogonal. -/
private theorem norm_inner_evalVec_le (hτ : 0 ≤ τ) {x a : ℝ} (h : x ≠ a) :
    ‖⟪evalVec τ x, evalVec τ a⟫_ℂ‖ ≤ 2 / |x - a| := by
  have h1 : pwFun τ (evalVec τ a) x
      = TauCeti.paleyWienerFunction (Real.pi * τ) (fun s : ℝ ↦ exp (I * s * (-a : ℂ))) x := by
    have ht : 0 ≤ Real.pi * τ := by positivity
    refine congrFun (TauCeti.paleyWienerFunction_congr_ae_restrict ht ?_) _
    have h2 : evalVec τ a =ᵐ[volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ))]
        fun s : ℝ ↦ exp (-(I * s * a)) := MemLp.coeFn_toLp _
    filter_upwards [h2] with s hs
    rw [hs, mul_neg]
  have h3 : (x : ℂ) + -(a : ℂ) = ((x - a : ℝ) : ℂ) := by
    push_cast
    ring
  have h4 : (x : ℂ) + -(a : ℂ) ≠ 0 := by
    rw [h3, ofReal_ne_zero]
    exact sub_ne_zero.2 h
  rw [inner_evalVec hτ, h1, TauCeti.paleyWienerFunction_cexp_mul _ h4, h3, norm_div, norm_mul,
    ← ofReal_mul, ← ofReal_sin, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Complex.norm_two]
  gcongr
  exact mul_le_of_le_one_right zero_le_two (Real.abs_sin_le_one _)

/-- The sufficient condition of Theorem 2.3. -/
theorem isInterpolatingPW_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : IsInterpolatingPW τ Λ := by
  have hτ : 0 < τ := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  obtain ⟨K, hK, hfin⟩ := exists_finite_interpolation hΛ h
  intro v hv
  set V : ℝ := (∑' a : Λ, ‖v a‖ₑ ^ 2).toReal
  have hsum : ∀ S : Finset Λ, ∑ a ∈ S, ‖v a‖ ^ 2 ≤ V := by
    intro S
    have h1 := ENNReal.toReal_mono hv.ne (sum_le_tsum (f := fun a : Λ ↦ ‖v a‖ₑ ^ 2) S)
    rw [ENNReal.toReal_sum fun a _ ↦ by finiteness] at h1
    simpa using h1
  have hsub : ∀ S : Finset Λ, ∃ φ : PWDensity τ, ‖φ‖ ≤ √(K * V / (2 * Real.pi)) ∧
      ∀ a ∈ S, ⟪evalVec τ a, φ⟫_ℂ = v a := by
    intro S
    obtain ⟨f, hf, hfv, hfi⟩ := hfin v (S.map (Function.Embedding.subtype _)) (by
      intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact b.property)
    obtain ⟨φ, hφ⟩ := hf.exists_density hτ.le
    refine ⟨φ, Real.le_sqrt_of_sq_le ?_, fun a ha ↦ ?_⟩
    · rw [← hφ, lintegral_pwFun hτ.le, Finset.sum_map] at hfi
      have h2 := hsum S
      have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).1 hfi
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact h3.trans (mul_le_mul_of_nonneg_left h2 hK)
    · rw [inner_evalVec hτ.le, hφ]
      exact hfv a (Finset.mem_map_of_mem _ ha)
  obtain ⟨φ, -, hφ⟩ := exists_forall_inner_eq (fun a : Λ ↦ evalVec τ a) (fun a : Λ ↦ v a) hsub
  refine ⟨pwFun τ φ, memPW_pwFun hτ.le φ, fun a ha ↦ ?_⟩
  rw [← inner_evalVec hτ.le]
  exact hφ ⟨a, ha⟩

/-- If `Λ` is interpolating, the problems `f(b) = 1`, `f = 0` on `Λ \ {b}` have solutions with
uniformly bounded norms (open mapping theorem). -/
theorem exists_dual_of_isInterpolatingPW (hτ : 0 ≤ τ) (h : IsInterpolatingPW τ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Λ, ∃ φ : PWDensity τ, ‖φ‖ ≤ C ∧ pwFun τ φ b = 1 ∧
      ∀ a ∈ Λ, a ≠ b → pwFun τ φ a = 0 := by
  classical
  have hle : ∀ (a : Λ) (w : lp (fun _ : Λ ↦ ℂ) 2), ‖w a‖ ≤ 1 * ‖w‖ :=
    fun a w ↦ (one_mul ‖w‖).symm ▸ lp.norm_apply_le_norm two_ne_zero w a
  let ev : Λ → lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] ℂ := fun a ↦
    LinearMap.mkContinuous
      { toFun := fun w ↦ w a
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 (hle a)
  let T : Λ → PWDensity τ × lp (fun _ : Λ ↦ ℂ) 2 →L[ℂ] ℂ := fun a ↦
    (innerSL ℂ (evalVec τ a)).comp (ContinuousLinearMap.fst ℂ _ _)
      - (ev a).comp (ContinuousLinearMap.snd ℂ _ _)
  let Γ : Submodule ℂ (PWDensity τ × lp (fun _ : Λ ↦ ℂ) 2) := ⨅ a : Λ, (T a).ker
  have hΓ : ∀ p, p ∈ Γ ↔ ∀ a : Λ, pwFun τ p.1 (a : ℝ) = p.2 a := by
    intro p
    simp only [Γ, Submodule.mem_iInf]
    refine forall_congr' fun a ↦ ?_
    rw [← inner_evalVec hτ]
    exact sub_eq_zero
  have hΓc : IsClosed (Γ : Set (PWDensity τ × lp (fun _ : Λ ↦ ℂ) 2)) := by
    simp only [Γ, Submodule.coe_iInf]
    exact isClosed_iInter fun a ↦ (T a).isClosed_ker
  have : CompleteSpace Γ := hΓc.completeSpace_coe
  let P : Γ →L[ℂ] lp (fun _ : Λ ↦ ℂ) 2 := (ContinuousLinearMap.snd ℂ _ _).comp Γ.subtypeL
  have hsurj : Function.Surjective P := by
    intro y
    set v : ℝ → ℂ := fun a ↦ if ha : a ∈ Λ then y ⟨a, ha⟩ else 0
    have hva : ∀ a : Λ, v a = y a := fun a ↦ dite_eq_left a.property
    have hvs : ∑' a : Λ, ‖v a‖ₑ ^ 2 < ∞ := by
      have h1 : Summable fun a : Λ ↦ ‖y a‖ ^ 2 := by
        have := (lp.memℓp y).summable (p := 2) (by norm_num)
        simpa using this
      have h2 := h1.tsum_ofReal_lt_top
      refine lt_of_eq_of_lt (tsum_congr fun a ↦ ?_) h2
      rw [hva, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    obtain ⟨f, hf, hfv⟩ := h v hvs
    obtain ⟨φ, hφ⟩ := hf.exists_density hτ
    refine ⟨⟨(φ, y), (hΓ _).2 fun a ↦ ?_⟩, rfl⟩
    rw [hφ, hfv a a.property, hva]
  obtain ⟨C, hC, hpre⟩ := P.exists_preimage_norm_le hsurj
  refine ⟨C, hC.le, fun b hb ↦ ?_⟩
  obtain ⟨p, hp, hpn⟩ := hpre (lp.single 2 (⟨b, hb⟩ : Λ) (1 : ℂ))
  have hp2 : (p : PWDensity τ × lp (fun _ : Λ ↦ ℂ) 2).2 = lp.single 2 (⟨b, hb⟩ : Λ) (1 : ℂ) := hp
  have hpa := (hΓ _).1 p.property
  rw [lp.norm_single (by norm_num), norm_one, mul_one] at hpn
  refine ⟨(p : PWDensity τ × lp (fun _ : Λ ↦ ℂ) 2).1, (norm_fst_le _).trans hpn, ?_,
    fun a ha hab ↦ ?_⟩
  · rw [hpa ⟨b, hb⟩, hp2, lp.single_apply_self]
  · rw [hpa ⟨a, ha⟩, hp2, lp.single_apply_ne]
    exact fun h' ↦ hab (congrArg Subtype.val h')

/-- The necessary condition of Theorem 2.3. -/
theorem bnUpperDensity_le_of_isInterpolatingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsInterpolatingPW τ Λ) : bnUpperDensity Λ ≤ ENNReal.ofReal τ := by
  classical
  obtain ⟨C, hC, hdual⟩ := exists_dual_of_isInterpolatingPW hτ.le h
  obtain ⟨e, he⟩ := exists_latticeBasis hτ
  set c := √(2 * Real.pi * τ)
  have hc0 : 0 < c := by positivity
  choose! F hF hF1 hF0 using hdual
  have hcoef : ∀ (k : ℤ) (a : ℝ), (k : ℝ) ≠ τ * a →
      ‖⟪e k, evalVec τ a⟫_ℂ‖ ^ 2 ≤ 4 * τ ^ 2 / c ^ 2 * (((k : ℝ) - τ * a) ^ 2)⁻¹ := by
    intro k a hk
    have hne : (k : ℝ) / τ ≠ a := fun h' ↦ hk (by rw [← h']; field_simp)
    have h1 := norm_inner_evalVec_le hτ.le hne
    have h2 : ‖⟪e k, evalVec τ a⟫_ℂ‖ = c⁻¹ * ‖⟪evalVec τ (k / τ), evalVec τ a⟫_ℂ‖ := by
      rw [he k, inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, norm_real,
        Real.norm_of_nonneg hc0.le]
    have h3 : (k : ℝ) / τ - a = (k - τ * a) / τ := by field_simp
    rw [h3, abs_div, abs_of_pos hτ, div_div_eq_mul_div] at h1
    have h4 := pow_le_pow_left₀ (norm_nonneg _)
      (h2.le.trans (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc0.le))) 2
    refine h4.trans_eq ?_
    rw [mul_pow, div_pow, mul_pow, inv_pow, sq_abs]
    ring
  have key : ∀ η : ℝ, 0 < η → η < 1 → bnUpperDensity Λ ≤ ENNReal.ofReal (τ / (1 - η)) := by
    intro η hη hη1
    have h1η : 0 < 1 - η := by linarith
    set A : ℝ := 16 * τ / c ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    set R : ℝ := max (1 / τ) (A * C ^ 2 / η ^ 2)
    have hR0 : 0 < R := lt_max_of_lt_left (by positivity)
    have hτR : 1 ≤ τ * R := by
      have := mul_le_mul_of_nonneg_left (le_max_left (1 / τ) (A * C ^ 2 / η ^ 2)) hτ.le
      rwa [mul_one_div_cancel hτ.ne'] at this
    set ε : ℝ := √(A / R) with hε
    have hCε : C * ε ≤ η := by
      have h1 : A * C ^ 2 ≤ R * η ^ 2 :=
        (div_le_iff₀ (by positivity)).1 (le_max_right (1 / τ) (A * C ^ 2 / η ^ 2))
      have h2 : (C * ε) ^ 2 ≤ η ^ 2 := by
        rw [mul_pow, hε, Real.sq_sqrt (div_nonneg hA0 hR0.le), mul_div_assoc', div_le_iff₀ hR0]
        linarith
      exact (pow_le_pow_iff_left₀ (by positivity) hη.le two_ne_zero).1 h2
    refine bnUpperDensity_le_of_forall (C := (2 * τ * R + 1) / (1 - η)) fun x r hr ↦ ?_
    have hfin := finite_inter_Ioo_of_separated hΛ x (r + x)
    set S := hfin.toFinset with hS
    have hSm : ∀ a ∈ S, a ∈ Λ ∧ x < a ∧ a < r + x := by
      intro a ha
      rw [hS, Finite.mem_toFinset] at ha
      exact ⟨ha.1, ha.2.1, ha.2.2⟩
    set r' := r + 2 * R with hr'
    have hr'0 : 0 < r' := by positivity
    have hJfin : {k : ℤ | (k : ℝ) / τ ∈ Ioo (x - R) (r' + (x - R))}.Finite := by
      refine (finite_Icc ⌊τ * (x - R)⌋ ⌈τ * (r' + (x - R))⌉).subset fun k hk ↦ ?_
      obtain ⟨h1, h2⟩ := hk
      rw [lt_div_iff₀ hτ] at h1
      rw [div_lt_iff₀ hτ] at h2
      constructor
      · exact Int.floor_le_iff.2 (by linarith)
      · exact Int.le_ceil_iff.2 (by linarith)
    set J := hJfin.toFinset with hJ
    have hJcard : (J.card : ℝ) ≤ τ * r' + 1 := by
      have h1 := abs_ncard_lattice_sub_le hτ hr'0 (x - R)
      have h2 : ((range fun k : ℤ ↦ (k : ℝ) / τ) ∩ Ioo (x - R) (r' + (x - R))).ncard
          = J.card := by
        rw [hJ, ← ncard_eq_toFinset_card _ hJfin, inter_comm, ← image_preimage_eq_inter_range,
          ncard_image_of_injective]
        · rfl
        · intro a b hab
          have := (div_left_inj₀ hτ.ne').1 hab
          exact_mod_cast this
      rw [h2] at h1
      linarith [(abs_le.1 h1).2]
    have happ : ∀ a ∈ S, ‖evalVec τ a - ∑ k ∈ J, ⟪e k, evalVec τ a⟫_ℂ • e k‖ ≤ ε := by
      intro a ha
      set y := evalVec τ a - ∑ k ∈ J, ⟪e k, evalVec τ a⟫_ℂ • e k with hy
      have hrepr : ∀ k : ℤ, e.repr y k = if k ∈ J then 0 else ⟪e k, evalVec τ a⟫_ℂ := by
        intro k
        rw [e.repr_apply_apply, hy, inner_sub_right, inner_sum]
        simp only [inner_smul_right, orthonormal_iff_ite.1 e.orthonormal, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq]
        split_ifs <;> simp
      rw [← e.repr.norm_map]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (Real.sqrt_nonneg _) fun T ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [Real.sq_sqrt (by positivity)]
      simp only [hrepr, apply_ite norm, norm_zero, ite_pow, zero_pow two_ne_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have hfar : ∀ k ∈ T.filter (· ∉ J), τ * R ≤ |(k : ℝ) - τ * a| := by
        intro k hk
        have hk' := (Finset.mem_filter.1 hk).2
        rw [hJ, Finite.mem_toFinset, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt, not_lt] at hk'
        obtain ⟨-, h1, h2⟩ := hSm a ha
        rcases hk' with h3 | h3
        · rw [div_le_iff₀ hτ] at h3
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          nlinarith
        · rw [le_div_iff₀ hτ] at h3
          refine le_trans ?_ (le_abs_self _)
          have h4 : τ * (a + R) ≤ τ * (r' + (x - R)) :=
            mul_le_mul_of_nonneg_left (by linarith) hτ.le
          linarith
      calc ∑ k ∈ T.filter (· ∉ J), ‖⟪e k, evalVec τ a⟫_ℂ‖ ^ 2
          ≤ ∑ k ∈ T.filter (· ∉ J), 4 * τ ^ 2 / c ^ 2 * (((k : ℝ) - τ * a) ^ 2)⁻¹ := by
            refine Finset.sum_le_sum fun k hk ↦ hcoef k a fun h' ↦ ?_
            have := hfar k hk
            rw [h', sub_self, abs_zero] at this
            linarith
        _ ≤ 4 * τ ^ 2 / c ^ 2 * (4 / (τ * R)) := by
            rw [← Finset.mul_sum]
            gcongr
            exact sum_inv_sq_le hτR _ hfar
        _ = A / R := by
            rw [hA]
            field_simp
            ring
    have hcard := card_mul_le_of_biorthogonal (ι := ℝ) e.orthonormal (S := S) (J := J)
      (k := fun a ↦ evalVec τ a) (F := F) (C := C) (ε := ε)
      (fun b hb ↦ hF b (hSm b hb).1) (fun a ha b hb ↦ by
        rw [inner_evalVec hτ.le]
        split_ifs with hab
        · rw [hab]
          exact hF1 b (hSm b hb).1
        · exact hF0 b (hSm b hb).1 a (hSm a ha).1 hab) happ
    have hn : (S.card : ℝ) ≤ τ / (1 - η) * r + (2 * τ * R + 1) / (1 - η) := by
      rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ h1η]
      have h1 : (S.card : ℝ) * (1 - η) ≤ S.card * (1 - C * ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h2 : τ * r' + 1 = τ * r + (2 * τ * R + 1) := by
        rw [hr']
        ring
      linarith only [h1, h2, hcard, hJcard]
    rw [hfin.encard_eq_coe_toFinset_card, ← hS]
    refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal hn)
    simp
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (τ / (1 - η))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (τ / (1 - 0)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact tendsto_const_nhds.div (tendsto_const_nhds.sub tendsto_id) (by norm_num)
  have h1 := ge_of_tendsto (b := bnUpperDensity Λ) hlim (by
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with η hη
    exact key η hη.1 hη.2)
  simpa using h1

/-- **Theorem 2.3** (Beurling). Let `Λ` be a separated real sequence. If `D⁺_BN(Λ) < τ`, then `Λ` is
an interpolating sequence for `PW_τ`; if `Λ` is an interpolating sequence for `PW_τ`, then
`D⁺_BN(Λ) ≤ τ`. -/
theorem theorem2_3 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (bnUpperDensity Λ < ENNReal.ofReal τ → IsInterpolatingPW τ Λ) ∧
      (IsInterpolatingPW τ Λ → bnUpperDensity Λ ≤ ENNReal.ofReal τ) := by
  exact ⟨isInterpolatingPW_of_bnUpperDensity_lt hΛ, bnUpperDensity_le_of_isInterpolatingPW hτ hΛ⟩

/-- A separated sequence with `D⁺_BN(Λ) < τ` is not a uniqueness set for `PW_τ`. -/
theorem not_isUniquenessPW_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) : ¬ IsUniquenessPW τ Λ := by
  classical
  intro hu
  obtain ⟨δ, -, hinj⟩ := injOn_floor_div hΛ
  have hcount : Λ.Countable :=
    (mapsTo_univ (fun a : ℝ ↦ ⌊a / δ⌋) Λ).countable_of_injOn hinj countable_univ
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Λ := by
    by_contra! hall
    exact Cardinal.not_countable_real (hcount.mono fun y _ ↦ hall y)
  have hsep' : IsSeparatedReal (insert x Λ) := by
    obtain ⟨d, hd, hsep⟩ := hΛ
    have hx' : ∃ d' : ℝ, 0 < d' ∧ ∀ a ∈ Λ, d' ≤ |x - a| := by
      by_cases hnear : ∃ a ∈ Λ, |x - a| < d / 2
      · obtain ⟨a, ha, hxa⟩ := hnear
        refine ⟨min (d / 2) |x - a|, lt_min (by positivity) (abs_pos.2 (sub_ne_zero.2
          fun h' ↦ hx (h' ▸ ha))), fun b hb ↦ ?_⟩
        rcases eq_or_ne a b with rfl | hab
        · exact min_le_right _ _
        refine (min_le_left _ _).trans ?_
        have h1 := hsep a ha b hb hab
        have h2 := abs_sub_le a x b
        rw [abs_sub_comm a x] at h2
        linarith
      · push Not at hnear
        exact ⟨d / 2, by positivity, hnear⟩
    obtain ⟨d', hd', hxd⟩ := hx'
    refine ⟨min d d', lt_min hd hd', fun a ha b hb hab ↦ ?_⟩
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (min_le_right _ _).trans (hxd b hb)
    · rw [abs_sub_comm]
      exact (min_le_right _ _).trans (hxd a ha)
    · exact (min_le_left _ _).trans (hsep a ha b hb hab)
  have hdens : bnUpperDensity (insert x Λ) < ENNReal.ofReal τ := by
    refine lt_of_le_of_lt ?_ h
    have hcnt : ∀ r : ℝ, upperCount (insert x Λ) r ≤ upperCount Λ r + (ENNReal.ofReal r)⁻¹ := by
      intro r
      refine iSup_le fun y ↦ ?_
      have h1 : (insert x Λ ∩ Ioo y (r + y)).encard ≤ (Λ ∩ Ioo y (r + y)).encard + 1 := by
        refine (encard_le_encard ?_).trans (encard_insert_le _ x)
        rintro z ⟨rfl | hz, hz'⟩
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨hz, hz'⟩
      refine (ENNReal.div_le_div_right (ENat.toENNReal_le.2 h1) _).trans ?_
      rw [ENat.toENNReal_add, ENat.toENNReal_one, ENNReal.add_div, one_div]
      gcongr
      exact le_iSup (fun y ↦ ((Λ ∩ Ioo y (r + y)).encard : ℝ≥0∞) / ENNReal.ofReal r) y
    have h2 : Tendsto (fun r : ℝ ↦ (ENNReal.ofReal r)⁻¹) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal_atTop.inv
      simpa using this
    have h3 := (tendsto_upperCount Λ).add h2
    rw [add_zero] at h3
    exact (limsup_le_limsup (.of_forall hcnt)).trans_eq h3.limsup_eq
  have hv : ∑' a : (insert x Λ : Set ℝ), ‖(if (a : ℝ) = x then 1 else 0 : ℂ)‖ₑ ^ 2 < ∞ := by
    rw [tsum_eq_single (⟨x, mem_insert _ _⟩ : (insert x Λ : Set ℝ)) fun a ha ↦ by
      rw [ite_eq_right fun h' ↦ ha (Subtype.ext h')]
      simp]
    simp
  obtain ⟨f, hf, hfv⟩ := isInterpolatingPW_of_bnUpperDensity_lt hsep' hdens
    (fun a ↦ if a = x then 1 else 0) hv
  have h0 : f = 0 := hu f hf fun a ha ↦ by
    rw [hfv a (mem_insert_of_mem _ ha), ite_eq_right fun h' : a = x ↦ hx (h' ▸ ha)]
  have h1 := hfv x (mem_insert _ _)
  rw [h0, ite_eq_left rfl] at h1
  exact zero_ne_one h1

end DHM

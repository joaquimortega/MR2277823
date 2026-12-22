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

/-- The weight `(1 + |y|)⁻²`. -/
private def weight (y : ℝ) : ℝ := ((1 + |y|) ^ 2)⁻¹

/-- The weight is nonnegative. -/
private theorem weight_nonneg (y : ℝ) : 0 ≤ weight y := by
  unfold weight
  positivity

/-- The weight is integrable. -/
private theorem integrable_weight : Integrable weight := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
  refine h.congr (.of_forall fun y ↦ ?_)
  simp only [weight, Real.norm_eq_abs]
  rw [Real.rpow_neg (by positivity), Real.rpow_two]

/-- The weight `(1 + |x|)⁻²` summed over the translates by a separated set is bounded. -/
private theorem exists_sum_weight_le (hΛ : IsSeparatedReal Λ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : ℝ) (S : Finset ℝ), ↑S ⊆ Λ →
      ∑ b ∈ S, weight (x - b) ≤ B := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ
  set δ := min δ₀ 1
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hsepδ : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b| := fun a ha b hb hab ↦
    (min_le_left _ _).trans (hsep a ha b hb hab)
  refine ⟨9 / (4 * δ) * ∫ y, weight y, mul_nonneg (by positivity) (integral_nonneg weight_nonneg),
    fun x S hS ↦ ?_⟩
  set J : ℝ → Set ℝ := fun b ↦ Ioo (b - δ / 2) (b + δ / 2) with hJ
  have hwx : Integrable fun y ↦ weight (x - y) := integrable_weight.comp_sub_left x
  have hb : ∀ b : ℝ, weight (x - b) ≤ 9 / (4 * δ) * ∫ y in J b, weight (x - y) := by
    intro b
    have h1 : ∀ y ∈ J b, 4 / 9 * weight (x - b) ≤ weight (x - y) := by
      intro y hy
      have h2 : |x - y| ≤ |x - b| + 1 / 2 := by
        refine (abs_sub_le x b y).trans ?_
        gcongr
        rw [abs_le]
        constructor <;> linarith [hy.1, hy.2]
      have h3 : 1 + |x - y| ≤ 3 / 2 * (1 + |x - b|) := by linarith [abs_nonneg (x - b)]
      have h4 := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 2)
      refine le_of_eq_of_le ?_ h4
      simp only [weight]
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
  have hdisj : (S : Set ℝ).PairwiseDisjoint J := by
    simpa only [sub_zero] using (pairwiseDisjoint_Ioo_of_separated hsepδ 0).subset hS
  calc ∑ b ∈ S, weight (x - b) ≤ ∑ b ∈ S, 9 / (4 * δ) * ∫ y in J b, weight (x - y) :=
        Finset.sum_le_sum fun b _ ↦ hb b
    _ = 9 / (4 * δ) * ∫ y in ⋃ b ∈ S, J b, weight (x - y) := by
      rw [← Finset.mul_sum, integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioo) hdisj
        fun _ _ ↦ hwx.integrableOn]
    _ ≤ 9 / (4 * δ) * ∫ y, weight y := by
      gcongr
      refine (setIntegral_le_integral hwx (.of_forall fun y ↦ weight_nonneg _)).trans_eq ?_
      exact integral_sub_left_eq_self weight volume x

/-- The Lagrange functions of a finite part `S` of `Λ`, with a constant that does not depend on
`S`. -/
private theorem exists_lagrange_family (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℝ, ↑S ⊆ Λ → ∀ b ∈ S, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      g 0 = 1 ∧ (∀ a ∈ S, a ≠ b → g (a - b) = 0) ∧
      ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * τ * |z.im|) / (1 + ‖z‖) ^ 2 := by
  obtain ⟨c, hcΛ, hcτ⟩ := exists_between h
  have hc : c ≠ ∞ := hcτ.ne_top
  set D := c.toReal with hD
  have hDτ : D < τ := (ENNReal.lt_ofReal_iff_toReal_lt hc).1 hcτ
  have hD0 : 0 < D := ENNReal.toReal_pos (bot_le.trans_lt hcΛ).ne' hc
  obtain ⟨L, δ, -, hδ, henum⟩ := exists_enumeration_of_bnUpperDensity_lt (D := D) hΛ
    (by rwa [hD, ENNReal.ofReal_toReal hc])
  obtain ⟨C, hC, hlag⟩ := exists_lagrange (L := L) hD0 hδ (sub_pos.2 hDτ)
  refine ⟨C, hC, fun S hS b hb ↦ ?_⟩
  obtain ⟨γ, hγ0, hγL, hγδ, hγΛ⟩ := henum b (hS hb)
  have hidx : ∀ a : ℝ, ∃ k : ℤ, a ∈ S → a ≠ b → k ≠ 0 ∧ γ k = a - b := by
    intro a
    by_cases ha : a ∈ S ∧ a ≠ b
    · obtain ⟨k, hk⟩ := hγΛ a (hS ha.1) ha.2
      exact ⟨k, fun _ _ ↦ hk⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ ha⟩
  choose idx hidx using hidx
  obtain ⟨g, hg, hg0, hgγ, hgb⟩ := hlag γ hγ0 hγL hγδ (S.sup fun a ↦ (idx a).natAbs)
  refine ⟨g, hg, hg0, fun a ha hab ↦ ?_, by simpa only [add_sub_cancel] using hgb⟩
  obtain ⟨hk0, hk⟩ := hidx a ha hab
  rw [← ofReal_sub, ← hk]
  refine hgγ _ hk0 ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Finset.le_sup (f := fun a ↦ (idx a).natAbs) ha

/-- The finite interpolation problems have solutions with uniformly controlled norms. -/
private theorem exists_finite_interpolation (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal τ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : ℝ → ℂ) (S : Finset ℝ), ↑S ⊆ Λ → ∃ f : ℂ → ℂ, MemPW τ f ∧
      (∀ a ∈ S, f a = v a) ∧
      ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (K * ∑ a ∈ S, ‖v a‖ ^ 2) := by
  obtain ⟨C, hC, hlag⟩ := exists_lagrange_family hΛ h
  obtain ⟨B, hB, hBS⟩ := exists_sum_weight_le hΛ
  set I : ℝ := ∫ y, weight y
  have hI0 : 0 ≤ I := integral_nonneg weight_nonneg
  refine ⟨C ^ 2 * B * I, mul_nonneg (by positivity) hI0, fun v S hS ↦ ?_⟩
  choose! g hg using hlag S hS
  set f : ℂ → ℂ := fun z ↦ ∑ b ∈ S, v b * g b (z - b) with hf
  have hfd : Differentiable ℂ f := by
    refine Differentiable.fun_sum fun b hb ↦ ?_
    exact ((hg b hb).1.comp (differentiable_id.sub_const _)).const_mul _
  have hfb : ∀ z : ℂ, ‖f z‖ ≤ (∑ b ∈ S, ‖v b‖ * C) * Real.exp (Real.pi * τ * |z.im|) := by
    intro z
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun b hb ↦ ?_
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((hg b hb).2.2.2 (z - b)).trans ?_) (norm_nonneg _)
    rw [sub_im, ofReal_im, sub_zero]
    exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  have hfR : ∀ x : ℝ, ‖f x‖ ^ 2 ≤ C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * weight (x - b) := by
    intro x
    have h1 : ‖f x‖ ≤ C * ∑ b ∈ S, ‖v b‖ * weight (x - b) := by
      rw [Finset.mul_sum]
      refine norm_sum_le_of_le _ fun b hb ↦ ?_
      rw [norm_mul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left (((hg b hb).2.2.2 (x - b)).trans_eq ?_) (norm_nonneg _)
      rw [← ofReal_sub, ofReal_im, norm_real, Real.norm_eq_abs, abs_zero, mul_zero,
        Real.exp_zero, mul_one, div_eq_mul_inv, weight]
    have h2 : (∑ b ∈ S, ‖v b‖ * weight (x - b)) ^ 2
        ≤ (∑ b ∈ S, weight (x - b)) * ∑ b ∈ S, ‖v b‖ ^ 2 * weight (x - b) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun b _ ↦ weight_nonneg _)
        (fun b _ ↦ mul_nonneg (sq_nonneg _) (weight_nonneg _)) fun b _ ↦ le_of_eq ?_
      ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow] at h3
    refine h3.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right (hBS x S hS)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) (weight_nonneg _))
  have hint : Integrable fun x : ℝ ↦ C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * weight (x - b) :=
    (integrable_finsetSum _ fun b _ ↦ (integrable_weight.comp_sub_right b).const_mul _).const_mul _
  have hIeq : ∫ x : ℝ, C ^ 2 * B * ∑ b ∈ S, ‖v b‖ ^ 2 * weight (x - b)
      = C ^ 2 * B * I * ∑ a ∈ S, ‖v a‖ ^ 2 := by
    rw [integral_const_mul,
      integral_finsetSum _ fun b _ ↦ (integrable_weight.comp_sub_right b).const_mul _,
      mul_assoc (C ^ 2 * B), Finset.mul_sum S _ I]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, integral_sub_right_eq_self weight b, mul_comm]
  have hfint : ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (C ^ 2 * B * I * ∑ a ∈ S, ‖v a‖ ^ 2) := by
    rw [← hIeq, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) (weight_nonneg _)))]
    refine lintegral_mono fun x ↦ ?_
    rw [enorm_sq_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal (hfR x)
  refine ⟨f, ⟨hfd, ⟨_, hfb⟩, ?_⟩, fun a ha ↦ ?_, hfint⟩
  · have hcont : Continuous fun x : ℝ ↦ f x := hfd.continuous.comp continuous_ofReal
    exact hcont.aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top.2
      (hfint.trans_lt ENNReal.ofReal_lt_top)
  · simp only [hf]
    rw [Finset.sum_eq_single_of_mem a ha]
    · rw [sub_self, (hg a ha).2.1, mul_one]
    · intro b hb hba
      rw [(hg b hb).2.2.1 a ha hba.symm, mul_zero]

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
  rw [inner_evalVec hτ, pwFun_evalVec hτ h, norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_two]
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

/-- The coefficients of `evalVec τ a` in the basis of the lattice `ℤ / τ`. -/
private theorem sq_norm_inner_latticeBasis_le (hτ : 0 < τ) {u : PWDensity τ} {k : ℤ}
    (hu : u = ((√(2 * Real.pi * τ))⁻¹ : ℂ) • evalVec τ (k / τ)) {a : ℝ} (hk : (k : ℝ) ≠ τ * a) :
    ‖⟪u, evalVec τ a⟫_ℂ‖ ^ 2 ≤ 2 * τ / Real.pi * (((k : ℝ) - τ * a) ^ 2)⁻¹ := by
  have hne : (k : ℝ) / τ ≠ a := fun h ↦ hk (by rw [← h]; field_simp)
  have h1 := norm_inner_evalVec_le hτ.le hne
  rw [inner_evalVec hτ.le, show (k : ℝ) / τ - a = (k - τ * a) / τ by field_simp, abs_div,
    abs_of_pos hτ, div_div_eq_mul_div] at h1
  rw [norm_inner_smul_evalVec hτ.le hu, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (by positivity)).trans_eq ?_
  have : (k : ℝ) - τ * a ≠ 0 := sub_ne_zero.2 hk
  rw [div_pow, sq_abs]
  field_simp

/-- `evalVec τ a` is close to its projection on the span of the elements of the basis whose indices
are close to `τ a`. -/
private theorem norm_evalVec_sub_sum_le (hτ : 0 < τ) {e : HilbertBasis ℤ ℂ (PWDensity τ)}
    (he : ∀ k : ℤ, e k = ((√(2 * Real.pi * τ))⁻¹ : ℂ) • evalVec τ (k / τ)) {R a : ℝ}
    (hR : 1 ≤ τ * R) {J : Finset ℤ} (hJ : ∀ k ∉ J, τ * R ≤ |(k : ℝ) - τ * a|) :
    ‖evalVec τ a - ∑ k ∈ J, ⟪e k, evalVec τ a⟫_ℂ • e k‖ ≤ √(8 / Real.pi / R) := by
  have hR0 : 0 < R := pos_of_mul_pos_right (one_pos.trans_le hR) hτ.le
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
  have hfar : ∀ k ∈ T.filter (· ∉ J), τ * R ≤ |(k : ℝ) - τ * a| := fun k hk ↦
    hJ k (Finset.mem_filter.1 hk).2
  calc ∑ k ∈ T.filter (· ∉ J), ‖⟪e k, evalVec τ a⟫_ℂ‖ ^ 2
      ≤ ∑ k ∈ T.filter (· ∉ J), 2 * τ / Real.pi * (((k : ℝ) - τ * a) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun k hk ↦ sq_norm_inner_latticeBasis_le hτ (he k) fun h ↦ ?_
        have := hfar k hk
        rw [h, sub_self, abs_zero] at this
        linarith
    _ ≤ 2 * τ / Real.pi * (4 / (τ * R)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_inv_sq_le hR _ hfar
    _ = 8 / Real.pi / R := by
        field_simp
        ring

/-- The necessary condition of Theorem 2.3. -/
theorem bnUpperDensity_le_of_isInterpolatingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsInterpolatingPW τ Λ) : bnUpperDensity Λ ≤ ENNReal.ofReal τ := by
  obtain ⟨C, hC, hdual⟩ := exists_dual_of_isInterpolatingPW hτ.le h
  obtain ⟨e, he⟩ := exists_latticeBasis hτ
  choose! F hF hF1 hF0 using hdual
  have key : ∀ η : ℝ, 0 < η → η < 1 → bnUpperDensity Λ ≤ ENNReal.ofReal (τ / (1 - η)) := by
    intro η hη hη1
    have h1η : 0 < 1 - η := by linarith
    set A : ℝ := 8 / Real.pi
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
    have hfin : (Λ ∩ Ioo x (r + x)).Finite :=
      (hΛ.finite_inter_Icc x (r + x)).subset (inter_subset_inter_right Λ Ioo_subset_Icc_self)
    set S := hfin.toFinset with hS
    have hSm : ∀ a ∈ S, a ∈ Λ ∧ x < a ∧ a < r + x := fun a ha ↦ hfin.mem_toFinset.1 ha
    set r' := r + 2 * R with hr'
    obtain ⟨J, hJ, hJcard⟩ := exists_finset_lattice_Ioo hτ (by positivity : 0 < r') (x - R)
    have happ : ∀ a ∈ S, ‖evalVec τ a - ∑ k ∈ J, ⟪e k, evalVec τ a⟫_ℂ • e k‖ ≤ ε := by
      refine fun a ha ↦ norm_evalVec_sub_sum_le hτ he hτR fun k hk ↦ ?_
      obtain ⟨-, h1, h2⟩ := hSm a ha
      rw [hJ, mem_Ioo, not_and_or, not_lt, not_lt, div_le_iff₀' hτ, le_div_iff₀' hτ] at hk
      rcases hk with h3 | h3
      · have := mul_le_mul_of_nonneg_left (show x - R ≤ a - R by linarith) hτ.le
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _)
      · have := mul_le_mul_of_nonneg_left
          (show a + R ≤ r' + (x - R) by linarith) hτ.le
        exact le_trans (by linarith) (le_abs_self _)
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
      linarith only [h1, h2, hcard, (abs_le.1 hJcard).2]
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
  intro hu
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Λ := by
    by_contra! hall
    exact Cardinal.not_countable_real (hΛ.countable.mono fun y _ ↦ hall y)
  have hv : ∑' a : (insert x Λ : Set ℝ), ‖(if (a : ℝ) = x then 1 else 0 : ℂ)‖ₑ ^ 2 < ∞ := by
    rw [tsum_eq_single (⟨x, mem_insert _ _⟩ : (insert x Λ : Set ℝ)) fun a ha ↦ by
      rw [ite_eq_right fun h' ↦ ha (Subtype.ext h')]
      simp]
    simp
  obtain ⟨f, hf, hfv⟩ := isInterpolatingPW_of_bnUpperDensity_lt (hΛ.insert x)
    ((bnUpperDensity_insert_le Λ x).trans_lt h)
    (fun a ↦ if a = x then 1 else 0) hv
  have h0 : f = 0 := hu f hf fun a ha ↦ by
    rw [hfv a (mem_insert_of_mem _ ha), ite_eq_right fun h' : a = x ↦ hx (h' ▸ ha)]
  have h1 := hfv x (mem_insert _ _)
  rw [h0, ite_eq_left rfl] at h1
  exact zero_ne_one h1

end DHM

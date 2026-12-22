/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Bernstein
public import DensitiesHarmonicMeasure.HilbertLemmas

/-!
# Sampling in the Paley–Wiener space: Theorem 2.2 (M08)

## Implementation notes

The proofs are those of the blueprint. The weak limit is taken along `Ultrafilter.of atTop`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DHM

variable {Λ : Set ℝ} {τ : ℝ}

/-- The evaluation vectors depend in a Lipschitz way on the point. -/
private theorem exists_norm_evalVec_sub_le (hτ : 0 ≤ τ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : ℝ, ‖evalVec τ y - evalVec τ z‖ ≤ L * |y - z| := by
  set μ := volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ))
  refine ⟨(measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * (Real.pi * τ),
    by positivity, fun y z ↦ ?_⟩
  have hb : ∀ᵐ s ∂μ, ‖(evalVec τ y - evalVec τ z : PWDensity τ) s‖
      ≤ Real.pi * τ * |y - z| := by
    filter_upwards [Lp.coeFn_sub (evalVec τ y) (evalVec τ z), coeFn_evalVec τ y, coeFn_evalVec τ z,
      ae_restrict_mem measurableSet_Ioc] with s hs hy hz hmem
    rw [hs, Pi.sub_apply, hy, hz]
    have hsplit : exp (-(I * s * y)) - exp (-(I * s * z))
        = exp (-(I * s * z)) * (exp (I * ((s * (z - y) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have h2 : ‖exp (-(I * s * z))‖ = 1 := by simp [norm_exp]
    rw [hsplit, norm_mul, h2, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s * (z - y))).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_sub_comm z y]
    gcongr
    exact abs_le.2 ⟨hmem.1.le, hmem.2⟩
  refine (Lp.norm_le_of_ae_bound (by positivity) hb).trans_eq ?_
  ring

/-- Equi-Lipschitz functions that converge pointwise converge uniformly on bounded intervals. -/
private theorem eventually_forall_Icc_norm_sub_le {l : Filter ℕ} {G : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    {L : ℝ} (hL0 : 0 ≤ L) (hG : ∀ n y z, ‖G n y - G n z‖ ≤ L * |y - z|)
    (hg : ∀ y z, ‖g y - g z‖ ≤ L * |y - z|) (hlim : ∀ y, Tendsto (fun n ↦ G n y) l (𝓝 (g y)))
    (A : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ n in l, ∀ y ∈ Icc (-A) A, ‖g y - G n y‖ ≤ η := by
  set ρ := η / (3 * (L + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hLρ : L * ρ ≤ η / 3 := by
    have h1 : (L + 1) * ρ = η / 3 := by
      rw [hρ]
      field_simp
    linarith
  obtain ⟨T, -, hTf, hT⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := -A) (b := A)) hρ0
  have hev : ∀ᶠ n in l, ∀ t ∈ T, ‖g t - G n t‖ < η / 3 := by
    rw [hTf.eventually_all]
    intro t _
    filter_upwards [Metric.tendsto_nhds.1 (hlim t) (η / 3) (by positivity)] with n hn
    rwa [← dist_eq_norm, dist_comm]
  filter_upwards [hev] with n hn y hy
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 (hT hy)
  rw [mem_ball, Real.dist_eq] at hyt
  have h1 : ‖g y - g t‖ ≤ η / 3 :=
    (hg y t).trans ((mul_le_mul_of_nonneg_left hyt.le hL0).trans hLρ)
  have h2 : ‖G n t - G n y‖ ≤ η / 3 := by
    refine (hG n t y).trans ((mul_le_mul_of_nonneg_left ?_ hL0).trans hLρ)
    rw [abs_sub_comm]
    exact hyt.le
  calc ‖g y - G n y‖ = ‖(g y - g t) + (g t - G n t) + (G n t - G n y)‖ := by
        congr 1
        ring
    _ ≤ η / 3 + η / 3 + η / 3 := norm_add₃_le.trans (by gcongr; exact (hn t ht).le)
    _ = η := by ring

/-- The sufficient condition of Theorem 2.2. -/
theorem isSamplingPW_of_lt_bnLowerDensity (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal τ < bnLowerDensity Λ) : IsSamplingPW τ Λ := by
  obtain ⟨C1, hC1⟩ := exists_tsum_le_lintegral hτ.le hΛ
  obtain ⟨c, hτc, hcΛ⟩ := exists_between h
  have hc : c ≠ ∞ := hcΛ.ne_top
  set t := c.toReal with ht
  have hτt : τ < t := (ENNReal.ofReal_lt_iff_lt_toReal hτ.le hc).1 hτc
  obtain ⟨K, -, hK⟩ := exists_norm_le_mul_of_lt_bnLowerDensity (t := t) (by positivity) hΛ
    (by rwa [ht, ENNReal.ofReal_toReal hc])
  obtain ⟨s, hs, hs0, -⟩ := exists_sinc (τ := t - τ) (by linarith)
  obtain ⟨Cs, hCs⟩ := hs.exp_type
  have hsR : ∀ x : ℝ, ‖s x‖ ≤ Cs := fun x ↦ by simpa using hCs x
  set S2 : ℝ≥0∞ := ∫⁻ x : ℝ, ‖s x‖ₑ ^ 2 with hS2
  have hS2top : S2 ≠ ∞ := hs.lintegral_ne_top
  have : Countable Λ := hΛ.countable.to_subtype
  set C2 : ℝ≥0∞ := ENNReal.ofReal (K ^ 2) * S2 with hC2
  have hC2top : C2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS2top
  refine ⟨max C1 C2.toNNReal, fun f hf ↦ ⟨(hC1 f hf).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  suffices h2 : ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ C2 * ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 by
    refine h2.trans ?_
    gcongr
    rw [ENNReal.coe_max, ENNReal.coe_toNNReal hC2top]
    exact le_max_right _ _
  have hsum : ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≠ ∞ := by
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.lintegral_ne_top) (hC1 f hf)
  obtain ⟨Cf, hCf⟩ := hf.exp_type
  set Q : ℝ → ℝ≥0∞ := fun x ↦ ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 * ‖s ((a - x : ℝ) : ℂ)‖ₑ ^ 2 with hQ
  have hQtop : ∀ x, Q x ≠ ∞ := by
    intro x
    have hle : Q x ≤ (∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2) * ENNReal.ofReal Cs ^ 2 := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hsR _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum (by finiteness)) hle
  have hpt : ∀ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (K ^ 2) * Q x := by
    intro x
    set m := √(Q x).toReal with hm
    set F : ℂ → ℂ := fun z ↦ f z * s (z - x) with hF
    have hFd : Differentiable ℂ F :=
      hf.differentiable.mul (hs.differentiable.comp (differentiable_id.sub_const _))
    have hFb : ∀ z : ℂ, ‖F z‖ ≤ Cf * Cs * Real.exp (Real.pi * t * |z.im|) := by
      intro z
      have h1 := hCf z
      have h2 := hCs (z - x)
      rw [sub_im, ofReal_im, sub_zero] at h2
      rw [hF, norm_mul]
      refine (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)).trans_eq ?_
      rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      ring
    have hFa : ∀ a ∈ Λ, ‖F a‖ ≤ m := by
      intro a ha
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := le_tsum (f := fun a : Λ ↦
        ‖f (a : ℝ)‖ₑ ^ 2 * ‖s ((a - x : ℝ) : ℂ)‖ₑ ^ 2) ⟨a, ha⟩
      have h2 := ENNReal.toReal_mono (hQtop x) h1
      simpa [hF, mul_pow] using h2
    have h1 := hK F hFd ⟨_, hFb⟩ m hFa x
    have h2 : ‖f x‖ ≤ K * m := by simpa [hF, hs0] using h1
    have h3 : ‖f x‖ ^ 2 ≤ K ^ 2 * (Q x).toReal := by
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rwa [mul_pow, hm, Real.sq_sqrt ENNReal.toReal_nonneg] at this
    have h4 := ENNReal.ofReal_le_ofReal h3
    rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
      ENNReal.ofReal_mul (sq_nonneg K), ENNReal.ofReal_toReal (hQtop x)] at h4
  have hsm : ∀ a : ℝ, Measurable fun x : ℝ ↦ ‖s ((a - x : ℝ) : ℂ)‖ₑ ^ 2 := by
    intro a
    have h1 : Continuous fun x : ℝ ↦ s ((a - x : ℝ) : ℂ) :=
      hs.differentiable.continuous.comp (by fun_prop)
    exact h1.eNorm.measurable.pow_const 2
  calc ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ ∫⁻ x, ENNReal.ofReal (K ^ 2) * Q x := lintegral_mono hpt
    _ = ENNReal.ofReal (K ^ 2) * ∫⁻ x, Q x :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (K ^ 2) * ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 * S2 := by
      congr 1
      rw [hQ, lintegral_tsum fun a : Λ ↦ ((hsm a).const_mul _).aemeasurable]
      refine tsum_congr fun a ↦ ?_
      rw [lintegral_const_mul _ (hsm a), hS2,
        lintegral_sub_left_eq_self (fun y : ℝ ↦ ‖s y‖ₑ ^ 2)]
    _ = C2 * ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 := by
      rw [ENNReal.tsum_mul_right, hC2]
      ring

/-- The integral of `|F|²` on the real line is invariant under real translations. -/
private theorem lintegral_enorm_sq_add_right (F : ℂ → ℂ) (c : ℝ) :
    ∫⁻ y : ℝ, ‖F (y + c)‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖F y‖ₑ ^ 2 := by
  simpa using lintegral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ ‖F y‖ₑ ^ 2) c

/-- Compactness: a subsequence (along an ultrafilter) of the translates of functions of the unit
ball of `PW_τ` converges to a function of `PW_τ`, uniformly on bounded intervals. -/
private theorem exists_tendsto_translate (hτ : 0 ≤ τ) {φ : ℕ → PWDensity τ} (hφ : ∀ n, ‖φ n‖ ≤ 1)
    (x : ℕ → ℝ) :
    ∃ (χ : PWDensity τ) (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop ∧
      ∀ A η : ℝ, 0 < η → ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ Icc (-A) A,
        ‖pwFun τ χ y - pwFun τ (φ n) (y + x n)‖ ≤ η := by
  choose ψ hψ using fun n ↦ ((memPW_pwFun hτ (φ n)).comp_add_const (x n)).exists_density hτ
  have hψ1 : ∀ n, ‖ψ n‖ ≤ 1 := by
    intro n
    have h1 : ENNReal.ofReal (2 * Real.pi * ‖ψ n‖ ^ 2)
        = ENNReal.ofReal (2 * Real.pi * ‖φ n‖ ^ 2) := by
      rw [← lintegral_pwFun hτ, ← lintegral_pwFun hτ, hψ n]
      exact lintegral_enorm_sq_add_right (pwFun τ (φ n)) (x n)
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1
    have h2 : ‖ψ n‖ ^ 2 = ‖φ n‖ ^ 2 := mul_left_cancel₀ (by positivity) h1
    rw [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h2
    exact h2 ▸ hφ n
  obtain ⟨χ, hχ1, hχ⟩ := exists_tendsto_inner (Ultrafilter.of (atTop : Filter ℕ)) hψ1
  obtain ⟨L, hL0, hL⟩ := exists_norm_evalVec_sub_le (τ := τ) hτ
  have hlip : ∀ χ' : PWDensity τ, ‖χ'‖ ≤ 1 → ∀ y z : ℝ,
      ‖pwFun τ χ' y - pwFun τ χ' z‖ ≤ L * |y - z| := by
    intro χ' h1 y z
    rw [← inner_evalVec hτ, ← inner_evalVec hτ, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    simpa using mul_le_mul (hL y z) h1 (norm_nonneg _) (by positivity)
  refine ⟨χ, Ultrafilter.of atTop, Ultrafilter.of_le _, fun A η hη ↦ ?_⟩
  have h := eventually_forall_Icc_norm_sub_le (G := fun n y ↦ pwFun τ (ψ n) y)
    (g := fun y ↦ pwFun τ χ y) hL0 (fun n ↦ hlip (ψ n) (hψ1 n)) (hlip χ hχ1)
    (fun y ↦ by simpa only [inner_evalVec hτ] using hχ (evalVec τ y)) A hη
  simpa only [hψ] using h

/-- The integrals of an integrable function over the complements of growing intervals tend to
zero. -/
private theorem tendsto_setLIntegral_tail {W : ℝ → ℝ≥0∞} (hWm : Measurable W)
    (hW : ∫⁻ y, W y ≠ ∞) (δ : ℝ) :
    Tendsto (fun A : ℕ ↦ ∫⁻ y in {y : ℝ | (A : ℝ) - δ < |y|}, W y) atTop (𝓝 0) := by
  have htm : ∀ A : ℕ, MeasurableSet {y : ℝ | (A : ℝ) - δ < |y|} :=
    fun A ↦ measurableSet_lt measurable_const measurable_norm
  have h1 : Tendsto (fun A : ℕ ↦ ∫⁻ y, {y : ℝ | (A : ℝ) - δ < |y|}.indicator W y) atTop
      (𝓝 (∫⁻ _ : ℝ, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence W (fun A ↦ hWm.indicator (htm A))
      (fun A ↦ .of_forall fun y ↦ indicator_le_self _ _ _) hW (.of_forall fun y ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|y| + δ)] with A hA
    rw [indicator_of_notMem]
    simp only [mem_ofPred_eq, not_lt]
    linarith
  rw [lintegral_zero] at h1
  refine h1.congr fun A ↦ ?_
  rw [lintegral_indicator (htm A)]

/-- The sum of `|u(a - c)|²` over a `δ`-separated set, if `|u(a - c)| ≤ η` for `|a - c| ≤ A` and
`|u|²` has the local majorant `W`. -/
private theorem tsum_enorm_sq_sub_le {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) {u : ℝ → ℂ} {W : ℝ → ℝ≥0∞}
    (hW : ∀ y, ‖u y‖ₑ ^ 2 ≤ ∫⁻ t in Ioo (y - δ / 2) (y + δ / 2), W t) {c A η : ℝ}
    (h : ∀ a ∈ Λ, |a - c| ≤ A → ‖u (a - c)‖ ≤ η) :
    ∑' a : Λ, ‖u (a - c)‖ₑ ^ 2 ≤ (⌊2 * A / δ⌋₊ + 1 : ℕ) * ENNReal.ofReal η ^ 2
      + ∫⁻ y in {y : ℝ | A - δ / 2 < |y|}, W y := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not T (fun a : Λ ↦ |(a : ℝ) - c| ≤ A)]
  refine add_le_add ?_ ?_
  · rw [← nsmul_eq_mul]
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal η ^ 2) fun a ha ↦ ?_).trans ?_
    · rw [← ofReal_norm]
      gcongr
      exact h a a.property (Finset.mem_filter.1 ha).2
    · refine smul_le_smul_of_nonneg_right ?_ zero_le
      have hsub : (((T.filter fun a : Λ ↦ |(a : ℝ) - c| ≤ A).map
          (Function.Embedding.subtype _) : Finset ℝ) : Set ℝ)
            ⊆ Λ ∩ Icc (c - A) (2 * A + (c - A)) := by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
        have h1 := abs_le.1 (Finset.mem_filter.1 ha).2
        refine ⟨a.property, ?_, ?_⟩ <;> simp only [Function.Embedding.subtype_apply] <;> linarith
      have h1 := (encard_le_encard hsub).trans
        (encard_inter_Icc_le_of_separated hδ hs (c - A) (2 * A))
      rwa [encard_coe_eq_coe_finsetCard, Finset.card_map, Nat.cast_le] at h1
  · refine (Finset.sum_le_sum fun a _ ↦ hW _).trans
      (sum_setLIntegral_Ioo_le_of_separated hs c W _ fun a ha y hy ↦ ?_)
    have h1 := not_le.1 (Finset.mem_filter.1 ha).2
    have h2 : |(a : ℝ) - c| - |y| ≤ δ / 2 :=
      (abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    rw [mem_ofPred_eq]
    linarith

/-- If `Λ` is a sampling sequence, a function of the unit ball of `PW_τ` that vanishes on a long
part of `Λ` around `x` is small at `x`, uniformly in `x`. -/
theorem exists_radius_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ (x : ℝ) (φ : PWDensity τ), ‖φ‖ ≤ 1 →
      (∀ a ∈ Λ, |a - x| ≤ R → pwFun τ φ a = 0) → ‖pwFun τ φ x‖ ≤ ε := by
  obtain ⟨C, hC⟩ := h
  by_contra hcon
  push Not at hcon
  have H := fun n : ℕ ↦ hcon (n + 1) (by positivity)
  choose x φ hφ hzero hlarge using H
  obtain ⟨χ, 𝒰, h𝒰le, huni⟩ := exists_tendsto_translate hτ.le hφ x
  set g : ℂ → ℂ := pwFun τ χ with hg
  have hgm : MemPW τ g := memPW_pwFun hτ.le χ
  have hg0 : g 0 ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := (huni 0 ε hε).exists
    have h1 := hn 0 (by simp)
    rw [ofReal_zero, h0, zero_sub, norm_neg, zero_add] at h1
    exact (hlarge n).not_ge h1
  obtain ⟨δ, hδ, hsep⟩ := id hΛ
  obtain ⟨C', hC'⟩ := exists_local_majorant hτ.le (half_pos hδ)
  obtain ⟨W, hWm, hWint, hWpt⟩ := hC' g hgm
  have hWtop : ∫⁻ y, W y ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hgm.lintegral_ne_top) hWint
  set tail : ℕ → ℝ≥0∞ := fun A ↦ ∫⁻ y in {y : ℝ | (A : ℝ) - δ / 2 < |y|}, W y
  have hbound : ∀ (A : ℕ) (η : ℝ), 0 < η →
      ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2
        ≤ C * ((⌊2 * (A : ℝ) / δ⌋₊ + 1 : ℕ) * ENNReal.ofReal η ^ 2 + tail A) := by
    intro A η hη
    obtain ⟨n, hn, hAn⟩ := ((huni A η hη).and
      (h𝒰le (eventually_ge_atTop A))).exists
    have hsamp := (hC _ (hgm.comp_add_const (-(x n)))).2
    rw [lintegral_enorm_sq_add_right g (-(x n))] at hsamp
    refine hsamp.trans (mul_le_mul_right ?_ _)
    have hval : ∀ a : Λ, g ((a : ℝ) + (-(x n) : ℝ)) = g (((a : ℝ) - x n : ℝ)) := by
      intro a
      push_cast
      ring_nf
    simp only [hval]
    refine tsum_enorm_sq_sub_le (u := fun y ↦ g y) hδ hsep (fun y ↦ hWpt y) fun a ha haA ↦ ?_
    have h1 := hn (a - x n) (abs_le.1 haA)
    rwa [← ofReal_add, sub_add_cancel, hzero n a ha (haA.trans (mod_cast hAn.trans n.le_succ)),
      sub_zero] at h1
  have hzero' : ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 = 0 := by
    have h1 : ∀ A : ℕ, ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 ≤ C * tail A := by
      intro A
      set N := ⌊2 * (A : ℝ) / δ⌋₊ + 1
      have h2 : Tendsto (fun η : ℝ ↦ (C : ℝ≥0∞) * ((N : ℕ) * ENNReal.ofReal η ^ 2 + tail A))
          (𝓝[>] 0) (𝓝 (C * ((N : ℕ) * ENNReal.ofReal 0 ^ 2 + tail A))) := by
        refine ENNReal.Tendsto.const_mul (Tendsto.add_const _ ?_) (.inr ENNReal.coe_ne_top)
        refine ENNReal.Tendsto.const_mul ?_ (.inr (ENNReal.natCast_ne_top _))
        exact ENNReal.Tendsto.pow
          ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      have h3 := ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun η hη ↦ hbound A η hη)
      simpa using h3
    have h4 : Tendsto (fun A ↦ (C : ℝ≥0∞) * tail A) atTop (𝓝 (C * 0)) :=
      ENNReal.Tendsto.const_mul
        (tendsto_setLIntegral_tail hWm hWtop (δ / 2)) (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h4
    exact le_antisymm (ge_of_tendsto' h4 h1) zero_le
  have hχ0 : χ = 0 := by
    rw [hg, lintegral_pwFun hτ.le, ENNReal.ofReal_eq_zero] at hzero'
    have h1 : ‖χ‖ ^ 2 ≤ 0 := by
      have : 0 < 2 * Real.pi := by positivity
      exact nonpos_of_mul_nonpos_right hzero' this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  have h1 := inner_evalVec hτ.le 0 χ
  rw [ofReal_zero, hχ0, inner_zero_right] at h1
  exact hg0 (by rw [hg, hχ0, ← h1])

/-- The necessary condition of Theorem 2.2. -/
theorem le_bnLowerDensity_of_isSamplingPW (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ)
    (h : IsSamplingPW τ Λ) : ENNReal.ofReal τ ≤ bnLowerDensity Λ := by
  obtain ⟨e, he⟩ := exists_latticeBasis hτ
  set c := √(2 * Real.pi * τ)
  have hc0 : 0 < c := by positivity
  have key : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ENNReal.ofReal (τ * (1 - ε ^ 2)) ≤ bnLowerDensity Λ := by
    intro ε hε hε1
    have hε2 : 0 ≤ 1 - ε ^ 2 := by nlinarith
    obtain ⟨R, -, hloc⟩ := exists_radius_of_isSamplingPW hτ hΛ h (ε := ε * c) (by positivity)
    refine le_bnLowerDensity_of_forall (C := (2 * τ * R + 1) * (1 - ε ^ 2)) fun x r _ ↦ ?_
    have hDC : τ * (1 - ε ^ 2) * r - (2 * τ * R + 1) * (1 - ε ^ 2)
        = (τ * (r - 2 * R) - 1) * (1 - ε ^ 2) := by ring
    rw [hDC]
    rcases le_or_gt r (2 * R) with hrR | hrR
    · have h1 : (τ * (r - 2 * R) - 1) * (1 - ε ^ 2) ≤ 0 := by
        have : τ * (r - 2 * R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hτ.le (by linarith)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hε2
      rw [ENNReal.ofReal_of_nonpos h1]
      exact zero_le
    rcases (Λ ∩ Ioo x (r + x)).finite_or_infinite with hfin | hinf
    swap
    · simp [hinf.encard_eq]
    set S := hfin.toFinset with hS
    set r' := r - 2 * R
    have hr'0 : 0 < r' := by linarith
    obtain ⟨J, hJ, hJcard⟩ := exists_finset_lattice_Ioo hτ hr'0 (x + R)
    have hcard : (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
      refine card_mul_le_of_forall_orthogonal e.orthonormal (k := fun a : ℝ ↦ evalVec τ a)
        fun γ hγ φ hφ horth ↦ ?_
      rw [hJ] at hγ
      have h1 : ‖pwFun τ φ ((γ / τ : ℝ))‖ ≤ ε * c := by
        refine hloc _ φ hφ fun a ha haR ↦ ?_
        rw [← inner_evalVec hτ.le]
        refine horth a ?_
        rw [hS, Finite.mem_toFinset]
        have := abs_le.1 haR
        exact ⟨ha, by linarith [hγ.1], by linarith [hγ.2]⟩
      rw [norm_inner_smul_evalVec hτ.le (he γ), inv_mul_le_iff₀ hc0, mul_comm c]
      exact h1
    have h3 : (τ * r' - 1) * (1 - ε ^ 2) ≤ S.card :=
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hJcard).1]) hε2).trans hcard
    refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
    rw [ENNReal.ofReal_natCast, hfin.encard_eq_coe_toFinset_card, ← hS]
    simp
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (τ * (1 - ε ^ 2))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (τ * (1 - 0 ^ 2)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    exact (by fun_prop : Continuous fun ε : ℝ ↦ τ * (1 - ε ^ 2)).tendsto 0
  have h1 := le_of_tendsto (b := bnLowerDensity Λ) hlim (by
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with ε hε
    exact key ε hε.1 hε.2)
  simpa using h1

/-- **Theorem 2.2** (Beurling). Let `Λ` be a separated real sequence. If `D⁻_BN(Λ) > τ`, then `Λ` is
a sampling sequence for `PW_τ`; if `Λ` is a sampling sequence for `PW_τ`, then `D⁻_BN(Λ) ≥ τ`. -/
theorem theorem2_2 (hτ : 0 < τ) (hΛ : IsSeparatedReal Λ) :
    (ENNReal.ofReal τ < bnLowerDensity Λ → IsSamplingPW τ Λ) ∧
      (IsSamplingPW τ Λ → ENNReal.ofReal τ ≤ bnLowerDensity Λ) := by
  exact ⟨isSamplingPW_of_lt_bnLowerDensity hτ hΛ, le_bnLowerDensity_of_isSamplingPW hτ hΛ⟩

end DHM

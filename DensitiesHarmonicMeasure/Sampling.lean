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

/-- In a `δ`-separated set, `a ↦ ⌊(a - c) / δ⌋` is injective. -/
private theorem injOn_floor_of_separated {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) (c : ℝ) :
    InjOn (fun a : ℝ ↦ ⌊(a - c) / δ⌋) Λ := by
  intro a ha b hb hab
  by_contra hne
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
  rw [div_sub_div_same, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
  have h2 := hsep a ha b hb hne
  rw [show a - c - (b - c) = a - b by ring] at h1
  linarith

/-- The number of points of a `δ`-separated set in an interval of length `L`. -/
private theorem card_le_of_separated {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) (c L : ℝ) (T : Finset ℝ)
    (hT : ∀ a ∈ T, a ∈ Λ ∧ c ≤ a ∧ a ≤ c + L) : T.card ≤ ⌊L / δ⌋₊ + 1 := by
  have h : T.card ≤ (Finset.Icc 0 ⌊L / δ⌋).card := by
    refine Finset.card_le_card_of_injOn (fun a : ℝ ↦ ⌊(a - c) / δ⌋) (fun a ha ↦ ?_)
      ((injOn_floor_of_separated hδ hsep c).mono fun a ha ↦ (hT a ha).1)
    obtain ⟨-, h1, h2⟩ := hT a ha
    rw [Finset.coe_Icc, mem_Icc]
    refine ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) hδ.le), Int.floor_le_floor ?_⟩
    gcongr
    linarith
  rw [Int.card_Icc, sub_zero] at h
  refine h.trans ?_
  rw [← Int.floor_toNat, Int.toNat_le]
  push_cast
  exact add_le_add (Int.self_le_toNat _) le_rfl

/-- A separated set is countable. -/
private theorem countable_of_separated (hΛ : IsSeparatedReal Λ) : Λ.Countable := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  exact (mapsTo_univ (fun a : ℝ ↦ ⌊(a - 0) / δ⌋) Λ).countable_of_injOn
    (injOn_floor_of_separated hδ hsep 0) countable_univ

/-- The evaluation vectors depend in a Lipschitz way on the point. -/
private theorem norm_evalVec_sub_le (hτ : 0 ≤ τ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z : ℝ, ‖evalVec τ y - evalVec τ z‖ ≤ L * |y - z| := by
  set μ := volume.restrict (Ioc (-(Real.pi * τ)) (Real.pi * τ))
  refine ⟨(measureUnivNNReal μ : ℝ) ^ (2 : ENNReal).toReal⁻¹ * (Real.pi * τ),
    by positivity, fun y z ↦ ?_⟩
  have hb : ∀ᵐ s ∂μ, ‖(evalVec τ y - evalVec τ z : PWDensity τ) s‖
      ≤ Real.pi * τ * |y - z| := by
    have h1 : ∀ x : ℝ, evalVec τ x =ᵐ[μ] fun s : ℝ ↦ exp (-(I * s * x)) :=
      fun x ↦ MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_sub (evalVec τ y) (evalVec τ z), h1 y, h1 z,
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
  have hL2 : ∀ u : ℂ → ℂ, Differentiable ℂ u → MemLp (fun x : ℝ ↦ u x) 2 volume →
      ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 ≠ ∞ := by
    intro u hu hu2
    have hc : Continuous fun x : ℝ ↦ u x := hu.continuous.comp continuous_ofReal
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (two_ne_zero) ENNReal.ofNat_ne_top
      hc.aestronglyMeasurable).1 hu2.eLpNorm_lt_top
    simpa using this.ne
  have hS2top : S2 ≠ ∞ := hL2 s hs.differentiable hs.memLp
  have : Countable Λ := (countable_of_separated hΛ).to_subtype
  set C2 : ℝ≥0∞ := ENNReal.ofReal (K ^ 2) * S2 with hC2
  have hC2top : C2 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS2top
  refine ⟨max C1 C2.toNNReal, fun f hf ↦ ⟨(hC1 f hf).trans (by gcongr; exact le_max_left _ _), ?_⟩⟩
  suffices h2 : ∫⁻ x : ℝ, ‖f x‖ₑ ^ 2 ≤ C2 * ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 by
    refine h2.trans ?_
    gcongr
    rw [ENNReal.coe_max, ENNReal.coe_toNNReal hC2top]
    exact le_max_right _ _
  have hsum : ∑' a : Λ, ‖f (a : ℝ)‖ₑ ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) (hC1 f hf)
    exact hL2 f hf.differentiable hf.memLp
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
  have hfn : ∀ n, MemPW τ (fun z ↦ pwFun τ (φ n) (z + x n)) :=
    fun n ↦ (memPW_pwFun hτ.le (φ n)).comp_add_const (x n)
  choose ψ hψ using fun n ↦ (hfn n).exists_density hτ.le
  have htrans : ∀ (F : ℂ → ℂ) (c : ℝ),
      ∫⁻ y : ℝ, ‖F (y + c)‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖F y‖ₑ ^ 2 := by
    intro F c
    have := lintegral_add_right_eq_self (μ := volume) (fun y : ℝ ↦ ‖F y‖ₑ ^ 2) c
    simpa using this
  have hψ1 : ∀ n, ‖ψ n‖ ≤ 1 := by
    intro n
    have h1 : ENNReal.ofReal (2 * Real.pi * ‖ψ n‖ ^ 2)
        = ENNReal.ofReal (2 * Real.pi * ‖φ n‖ ^ 2) := by
      rw [← lintegral_pwFun hτ.le, ← lintegral_pwFun hτ.le, hψ n]
      exact htrans (pwFun τ (φ n)) (x n)
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h1
    have h2 : ‖ψ n‖ ^ 2 = ‖φ n‖ ^ 2 := mul_left_cancel₀ (by positivity) h1
    rw [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero] at h2
    exact h2 ▸ hφ n
  set 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨χ, hχ1, hχ⟩ := exists_tendsto_inner 𝒰 hψ1
  set g : ℂ → ℂ := pwFun τ χ with hg
  have hgm : MemPW τ g := memPW_pwFun hτ.le χ
  have hlim : ∀ y : ℝ, Tendsto (fun n ↦ pwFun τ (ψ n) y) 𝒰 (𝓝 (g y)) := by
    intro y
    simpa only [inner_evalVec hτ.le] using hχ (evalVec τ y)
  have hg0 : ε ≤ ‖g 0‖ := by
    have h0 := (hlim 0).norm
    rw [ofReal_zero] at h0
    refine ge_of_tendsto h0 (.of_forall fun n ↦ ?_)
    have h1 : pwFun τ (ψ n) 0 = pwFun τ (φ n) (x n) := by
      rw [hψ n]
      simp
    rw [h1]
    exact (hlarge n).le
  obtain ⟨L, hL0, hL⟩ := norm_evalVec_sub_le (τ := τ) hτ.le
  have hlip : ∀ χ' : PWDensity τ, ‖χ'‖ ≤ 1 → ∀ y z : ℝ,
      ‖pwFun τ χ' y - pwFun τ χ' z‖ ≤ L * |y - z| := by
    intro χ' h1 y z
    rw [← inner_evalVec hτ.le, ← inner_evalVec hτ.le, ← inner_sub_left]
    refine (norm_inner_le_norm _ _).trans ?_
    simpa using mul_le_mul (hL y z) h1 (norm_nonneg _) (by positivity)
  have huni : ∀ A η : ℝ, 0 < η → ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ Icc (-A) A,
      ‖g y - pwFun τ (ψ n) y‖ ≤ η :=
    fun A η hη ↦ eventually_forall_Icc_norm_sub_le (G := fun n y ↦ pwFun τ (ψ n) y)
      (g := fun y ↦ g y) hL0 (fun n ↦ hlip (ψ n) (hψ1 n)) (hlip χ hχ1) hlim A hη
  obtain ⟨δ₀, hδ₀, hsep⟩ := id hΛ
  set δ := δ₀ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C', hC'⟩ := exists_local_majorant hτ.le hδ0
  obtain ⟨W, hWm, hWint, hWpt⟩ := hC' g hgm
  have hg2 : ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 ≠ ∞ := by
    rw [hg, lintegral_pwFun hτ.le]
    exact ENNReal.ofReal_ne_top
  have hWtop : ∫⁻ y, W y ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hg2) hWint
  set tail : ℕ → ℝ≥0∞ := fun A ↦ ∫⁻ y in {y : ℝ | (A : ℝ) - δ < |y|}, W y with htail
  have htm : ∀ A : ℕ, MeasurableSet {y : ℝ | (A : ℝ) - δ < |y|} :=
    fun A ↦ measurableSet_lt measurable_const measurable_norm
  have htail0 : Tendsto tail atTop (𝓝 0) := by
    have h1 : Tendsto (fun A : ℕ ↦ ∫⁻ y, {y : ℝ | (A : ℝ) - δ < |y|}.indicator W y) atTop
        (𝓝 (∫⁻ _ : ℝ, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence W (fun A ↦ hWm.indicator (htm A))
        (fun A ↦ .of_forall fun y ↦ indicator_le_self _ _ _) hWtop (.of_forall fun y ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (|y| + δ)] with A hA
      rw [indicator_of_notMem]
      simp only [mem_ofPred_eq, not_lt]
      linarith
    rw [lintegral_zero] at h1
    refine h1.congr fun A ↦ ?_
    rw [lintegral_indicator (htm A)]
  have hbound : ∀ (A : ℕ) (η : ℝ), 0 < η →
      ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2
        ≤ C * ((⌊2 * (A : ℝ) / δ₀⌋₊ + 1 : ℕ) * ENNReal.ofReal η ^ 2 + tail A) := by
    intro A η hη
    obtain ⟨n, hn, hAn⟩ := ((huni A η hη).and
      (h𝒰le (eventually_ge_atTop A))).exists
    have hsamp := (hC _ (hgm.comp_add_const (-(x n)))).2
    have h1 : ∫⁻ y : ℝ, ‖g (y + (-(x n) : ℝ))‖ₑ ^ 2 = ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 := by
      simpa using htrans g (-(x n))
    rw [h1] at hsamp
    refine hsamp.trans (mul_le_mul_right ?_ _)
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun T ↦ ?_
    have hval : ∀ a : Λ, g ((a : ℝ) + (-(x n) : ℝ)) = g (((a : ℝ) - x n : ℝ)) := by
      intro a
      push_cast
      ring_nf
    simp only [hval]
    rw [← Finset.sum_filter_add_sum_filter_not T (fun a : Λ ↦ |(a : ℝ) - x n| ≤ A)]
    refine add_le_add ?_ ?_
    · rw [← nsmul_eq_mul]
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal η ^ 2) fun a ha ↦ ?_).trans ?_
      · rw [Finset.mem_filter] at ha
        have h0 : pwFun τ (ψ n) (((a : ℝ) - x n : ℝ)) = 0 := by
          rw [hψ n]
          have h2 : (((a : ℝ) - x n : ℝ) : ℂ) + (x n : ℂ) = ((a : ℝ) : ℂ) := by
            push_cast
            ring
          simp only [h2]
          refine hzero n a a.property (ha.2.trans ?_)
          exact_mod_cast hAn.trans n.le_succ
        have h3 := hn ((a : ℝ) - x n) (abs_le.1 ha.2)
        rw [h0, sub_zero] at h3
        rw [← ofReal_norm]
        gcongr
      · refine smul_le_smul_of_nonneg_right ?_ zero_le
        rw [← Finset.card_map (Function.Embedding.subtype _)]
        refine card_le_of_separated hδ₀ hsep (x n - A) (2 * A) _ fun b hb ↦ ?_
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
        rw [Finset.mem_filter] at ha
        have := abs_le.1 ha.2
        refine ⟨a.property, ?_, ?_⟩ <;> simp only [Function.Embedding.subtype_apply] <;> linarith
    · set U := T.filter (fun a : Λ ↦ ¬|(a : ℝ) - x n| ≤ A) with hU
      set J : Λ → Set ℝ := fun a ↦ Ioo ((a : ℝ) - x n - δ) ((a : ℝ) - x n + δ)
      have hdisj : (U : Set Λ).PairwiseDisjoint J := by
        intro a _ b _ hab
        have h2 := hsep a a.property b b.property (Subtype.coe_injective.ne hab)
        rw [Function.onFun, Set.disjoint_left]
        intro y hy hy'
        have : |(a : ℝ) - b| < δ₀ := by
          rw [abs_lt]
          constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2]
        linarith
      calc ∑ a ∈ U, ‖g (((a : ℝ) - x n : ℝ))‖ₑ ^ 2 ≤ ∑ a ∈ U, ∫⁻ y in J a, W y :=
            Finset.sum_le_sum fun a _ ↦ hWpt _
        _ = ∫⁻ y in ⋃ a ∈ U, J a, W y :=
            (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm
        _ ≤ tail A := by
            refine lintegral_mono_set (iUnion₂_subset fun a ha y hy ↦ ?_)
            rw [hU, Finset.mem_filter, not_le] at ha
            have h2 : |(a : ℝ) - x n| - |y| ≤ δ := by
              refine (abs_sub_abs_le_abs_sub _ _).trans (abs_le.2 ⟨?_, ?_⟩) <;>
                linarith [hy.1, hy.2]
            rw [mem_ofPred_eq]
            linarith [ha.2]
  have hzero' : ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 = 0 := by
    have h1 : ∀ A : ℕ, ∫⁻ y : ℝ, ‖g y‖ₑ ^ 2 ≤ C * tail A := by
      intro A
      set N := ⌊2 * (A : ℝ) / δ₀⌋₊ + 1
      have h2 : Tendsto (fun η : ℝ ↦ (C : ℝ≥0∞) * ((N : ℕ) * ENNReal.ofReal η ^ 2 + tail A))
          (𝓝[>] 0) (𝓝 (C * ((N : ℕ) * ENNReal.ofReal 0 ^ 2 + tail A))) := by
        refine ENNReal.Tendsto.const_mul (Tendsto.add_const _ ?_) (.inr ENNReal.coe_ne_top)
        refine ENNReal.Tendsto.const_mul ?_ (.inr (ENNReal.natCast_ne_top _))
        exact ENNReal.Tendsto.pow
          ((ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      have h3 := ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun η hη ↦ hbound A η hη)
      simpa using h3
    have h4 : Tendsto (fun A ↦ (C : ℝ≥0∞) * tail A) atTop (𝓝 (C * 0)) :=
      ENNReal.Tendsto.const_mul htail0 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h4
    exact le_antisymm (ge_of_tendsto' h4 h1) zero_le
  have hχ0 : χ = 0 := by
    rw [hg, lintegral_pwFun hτ.le, ENNReal.ofReal_eq_zero] at hzero'
    have h1 : ‖χ‖ ^ 2 ≤ 0 := by
      have : 0 < 2 * Real.pi := by positivity
      exact nonpos_of_mul_nonpos_right hzero' this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  have : g 0 = 0 := by
    have h1 := inner_evalVec hτ.le 0 χ
    rw [ofReal_zero] at h1
    rw [hg, ← h1, hχ0, inner_zero_right]
  rw [this, norm_zero] at hg0
  linarith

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
    have hJfin : {k : ℤ | (k : ℝ) / τ ∈ Ioo (x + R) (r' + (x + R))}.Finite := by
      refine (finite_Icc ⌊τ * (x + R)⌋ ⌈τ * (r' + (x + R))⌉).subset fun k hk ↦ ?_
      obtain ⟨h1, h2⟩ := hk
      rw [lt_div_iff₀ hτ] at h1
      rw [div_lt_iff₀ hτ] at h2
      constructor
      · exact Int.floor_le_iff.2 (by linarith)
      · exact Int.le_ceil_iff.2 (by linarith)
    set J := hJfin.toFinset with hJ
    have hJcard : τ * r' - 1 ≤ J.card := by
      have h1 := abs_ncard_lattice_sub_le hτ hr'0 (x + R)
      have h2 : ((range fun k : ℤ ↦ (k : ℝ) / τ) ∩ Ioo (x + R) (r' + (x + R))).ncard
          = J.card := by
        rw [hJ, ← ncard_eq_toFinset_card _ hJfin, inter_comm, ← image_preimage_eq_inter_range,
          ncard_image_of_injective]
        · rfl
        · intro a b hab
          have := (div_left_inj₀ hτ.ne').1 hab
          exact_mod_cast this
      rw [h2] at h1
      linarith [(abs_le.1 h1).1]
    have hcard : (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
      refine card_mul_le_of_forall_orthogonal e.orthonormal (k := fun a : ℝ ↦ evalVec τ a)
        fun γ hγ φ hφ horth ↦ ?_
      rw [hJ, Finite.mem_toFinset] at hγ
      have h1 : ‖pwFun τ φ ((γ / τ : ℝ))‖ ≤ ε * c := by
        refine hloc _ φ hφ fun a ha haR ↦ ?_
        rw [← inner_evalVec hτ.le]
        refine horth a ?_
        rw [hS, Finite.mem_toFinset]
        have := abs_le.1 haR
        exact ⟨ha, by linarith [hγ.1], by linarith [hγ.2]⟩
      have h2 : ‖⟪e γ, φ⟫_ℂ‖ = c⁻¹ * ‖pwFun τ φ ((γ / τ : ℝ))‖ := by
        rw [he γ, inner_smul_left, inner_evalVec hτ.le, norm_mul, RCLike.norm_conj, norm_inv,
          norm_real, Real.norm_of_nonneg hc0.le]
      rw [h2, inv_mul_le_iff₀ hc0, mul_comm c]
      exact h1
    have h3 : (τ * r' - 1) * (1 - ε ^ 2) ≤ S.card :=
      (mul_le_mul_of_nonneg_right hJcard hε2).trans hcard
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

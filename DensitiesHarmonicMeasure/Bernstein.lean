/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Functions of exponential type bounded on the real line (M07)

Jensen's formula shows that such a function has at most the density of zeros of its type, and a
compactness argument gives the inequality `sup_ℝ |f| ≤ K sup_Λ |f|` for sequences `Λ` of larger
density.

## Implementation notes

The common lemma `le_of_forall_exists_zeros` of the two Jensen arguments assumes `0 ≤ t` (the
blueprint says that no sign is needed): for `t < 0` the pointwise bound of `log ‖f‖` fails at the
zeros of `f`, and both callers have `0 ≤ t`. No integral of the counting function is used.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {t D τ : ℝ} {f : ℂ → ℂ}

/-! ## The common lemma: Jensen's formula -/

private theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : (n + 1 : ℝ) * (1 - ((n + 1) / n : ℝ)⁻¹) = 1 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n + 1)
    rw [h2] at h3
    nlinarith

private theorem sum_log_add_eq (q J : ℕ) :
    ∑ j ∈ Finset.range J, Real.log (j + 1 + q) =
      Real.log ((J + q).factorial) - Real.log (q.factorial) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, show J + 1 + q = (J + q) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring_nf

private theorem sum_log_quotient_ge (q J : ℕ) (hJ : 1 ≤ J) :
    (J : ℝ) - (q + 1) * Real.log (J + q) - 1 ≤
      ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) := by
  have h1 : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
      J * Real.log (J + q) - ∑ j ∈ Finset.range J, Real.log (j + 1 + q) := by
    have h : ∀ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) =
        Real.log (J + q) - Real.log (j + 1 + q) := fun j _ ↦ by
      have : (0 : ℝ) < J := by exact_mod_cast hJ
      rw [Real.log_div (by positivity) (by positivity)]
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
    simp
  have h2 := log_factorial_le (J + q) (by omega)
  have h3 : 0 ≤ Real.log (q.factorial) :=
    Real.log_nonneg (by exact_mod_cast q.factorial_pos)
  rw [h1, sum_log_add_eq]
  push_cast at h2 ⊢
  linarith

private theorem integral_abs_sin : ∫ θ in (0 : ℝ)..2 * Real.pi, |Real.sin θ| = 4 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ |Real.sin θ|) volume a b := fun a b ↦
    Real.continuous_sin.abs.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun θ hθ ↦ ?_, integral_sin]
    · norm_num
    rw [uIcc_of_le Real.pi_nonneg] at hθ
    exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hθ)
  have h2 : ∫ θ in Real.pi..2 * Real.pi, |Real.sin θ| = 2 := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := Real.pi)
      (fun θ ↦ |Real.sin θ|) Real.pi
    simp only [Real.sin_add_pi, abs_neg, zero_add] at h
    rw [two_mul, ← h, h1]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi _ _), h1, h2]
  norm_num

private theorem circleAverage_add_mul_abs_im {R : ℝ} (hR : 0 ≤ R) (a b : ℝ) :
    Real.circleAverage (fun z : ℂ ↦ a + b * |z.im|) 0 R = a + b * (2 * R / Real.pi) := by
  have h : ∀ θ : ℝ, |(circleMap 0 R θ).im| = R * |Real.sin θ| := fun θ ↦ by
    simp [circleMap, exp_ofReal_mul_I_im, abs_mul, abs_of_nonneg hR]
  rw [Real.circleAverage_def]
  simp only [h, smul_eq_mul]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (((Real.continuous_sin.abs.const_mul R).const_mul b).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_abs_sin, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- Jensen's formula, as an inequality for a finite set of zeros of a function of exponential
type. -/
private theorem sum_log_le_of_zeros {t M R : ℝ} (ht : 0 ≤ t) (hR : 0 < R)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hM1 : 1 ≤ M)
    (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    (T : Finset ℂ) (hT : ∀ u ∈ T, f u = 0 ∧ ‖u‖ ≤ R) :
    ∑ u ∈ T, Real.log (R / ‖u‖) + Real.log ‖f 0‖ ≤ Real.log M + 2 * t * R := by
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hmero : MeromorphicOn f (closedBall 0 |R|) := (han.mono (subset_univ _)).meromorphicOn
  have hJ := MeromorphicOn.circleAverage_log_norm (c := 0) hR.ne' hmero
  set D := MeromorphicOn.divisor f (closedBall (0 : ℂ) |R|) with hD
  have hD0 : ∀ u, 0 ≤ D u := fun u ↦
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (han.mono (subset_univ _)) u
  have hf0 : AnalyticAt ℂ f 0 := hf.analyticAt 0
  have hDc : D 0 = 0 := by
    rw [hD, MeromorphicOn.divisor_apply hmero (mem_closedBall_self (abs_nonneg R)),
      hf0.meromorphicOrderAt_eq, hf0.analyticOrderAt_eq_zero.2 h0]
    simp
  have htc : meromorphicTrailingCoeffAt f 0 = f 0 :=
    hf0.meromorphicTrailingCoeffAt_of_ne_zero h0
  rw [hDc, htc] at hJ
  simp only [Int.cast_zero, zero_mul, add_zero, zero_sub, norm_neg] at hJ
  have hmem : ∀ u, D u ≠ 0 → ‖u‖ ≤ R := fun u hu ↦ by
    have := D.supportWithinDomain (Function.mem_support.2 hu)
    rwa [mem_closedBall_zero_iff, abs_of_pos hR] at this
  have hterm : ∀ u, 0 ≤ (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := fun u ↦ by
    by_cases hu : D u = 0
    · simp [hu]
    by_cases hu0 : u = 0
    · simp [hu0]
    refine mul_nonneg (by exact_mod_cast hD0 u) (Real.log_nonneg ?_)
    rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hu0)]
    exact hmem u hu
  have hsum : ∑ u ∈ T, Real.log (R / ‖u‖) ≤ ∑ᶠ u, (D u : ℝ) * Real.log (R * ‖u‖⁻¹) := by
    have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall _ _)
    have hsupp : (Function.support fun u ↦ (D u : ℝ) * Real.log (R * ‖u‖⁻¹)) ⊆
        (hfin.toFinset ∪ T : Finset ℂ) := fun u hu ↦ by
      rw [Finset.coe_union, hfin.coe_toFinset]
      refine Or.inl fun h ↦ hu ?_
      simp [h]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine le_trans (Finset.sum_le_sum fun u hu ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun u _ _ ↦ hterm u)
    obtain ⟨hfu, huR⟩ := hT u hu
    have hu0 : u ≠ 0 := fun h ↦ h0 (h ▸ hfu)
    have h1 : 1 ≤ D u := by
      have hua : AnalyticAt ℂ f u := hf.analyticAt u
      have hub : u ∈ closedBall (0 : ℂ) |R| := by
        rwa [mem_closedBall_zero_iff, abs_of_pos hR]
      have hne : analyticOrderAt f u ≠ ⊤ := fun htop ↦ by
        have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
          (mem_univ u) (analyticOrderAt_eq_top.1 htop)
        exact h0 (this (mem_univ 0))
      have hne0 : analyticOrderAt f u ≠ 0 := fun h ↦ (hua.analyticOrderAt_eq_zero.1 h) hfu
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact hne0 (by rw [← hn]; rfl)
      rw [hD, MeromorphicOn.divisor_apply hmero hub, hua.meromorphicOrderAt_eq, ← hn]
      simp only [ENat.map_natCast, WithTop.untop₀_coe]
      omega
    rw [← div_eq_mul_inv]
    have h2 : 0 ≤ Real.log (R / ‖u‖) :=
      Real.log_nonneg (by rwa [one_le_div (norm_pos_iff.2 hu0)])
    exact le_mul_of_one_le_left h2 (by exact_mod_cast h1)
  have havg : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤ Real.log M + 2 * t * R := by
    have hle : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤
        Real.circleAverage (fun z : ℂ ↦ Real.log M + Real.pi * t * |z.im|) 0 R := by
      refine Real.circleAverage_mono
        ((han.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm)
        (Continuous.continuousOn (by fun_prop)).circleIntegrable' fun z _ ↦ ?_
      have hpos : 0 ≤ Real.log M + Real.pi * t * |z.im| :=
        add_nonneg (Real.log_nonneg hM1) (by positivity)
      rcases eq_or_ne (f z) 0 with hz | hz
      · simpa [hz] using hpos
      refine (Real.log_le_log (norm_pos_iff.2 hz) (hM z)).trans_eq ?_
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    rw [circleAverage_add_mul_abs_im hR.le] at hle
    refine hle.trans_eq ?_
    field_simp
  linarith

private theorem le_of_forall_exists_zeros {t D C M : ℝ} (ht : 0 ≤ t) (hD : 0 < D) (hC : 0 ≤ C)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    (hz : ∀ J : ℕ, ∃ ζ : ℕ → ℂ, InjOn ζ (Iio J) ∧
      ∀ j < J, f (ζ j) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C) : D ≤ t := by
  by_contra! htD
  set q : ℕ := ⌈2 * D * C⌉₊
  have hqC : 2 * D * C ≤ q := Nat.le_ceil _
  set K : ℝ := Real.log (max M 1) + 2 * t * C - Real.log ‖f 0‖ + 1 with hK
  have key : ∀ J : ℕ, 1 ≤ J → (1 - t / D) * J ≤ (q + 1) * Real.log (J + q) + K := by
    intro J hJ
    have : (0 : ℝ) < J := by exact_mod_cast hJ
    obtain ⟨ζ, hinj, hζ⟩ := hz J
    set R : ℝ := J / (2 * D) + C with hR
    have hRpos : 0 < R := by positivity
    have hinj' : InjOn ζ (Finset.range J) := by rwa [Finset.coe_range]
    have hsum := sum_log_le_of_zeros (M := max M 1) ht hRpos hf h0 (le_max_right _ _)
      (fun z ↦ (hM z).trans (by gcongr; exact le_max_left _ _))
      ((Finset.range J).image ζ) (by
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_range] at hj
        refine ⟨(hζ j hj).1, (hζ j hj).2.trans ?_⟩
        have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
        rw [hR]
        gcongr)
    rw [Finset.sum_image hinj'] at hsum
    have hlow : ∑ j ∈ Finset.range J, Real.log ((J + q) / (j + 1 + q)) ≤
        ∑ j ∈ Finset.range J, Real.log (R / ‖ζ j‖) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hζ0 : ζ j ≠ 0 := fun h ↦ h0 (h ▸ (hζ j hj).1)
      have hjJ : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
      refine Real.log_le_log (by positivity) ?_
      have h1 : ((J : ℝ) + q) / (j + 1 + q) ≤ (J + 2 * D * C) / (j + 1 + 2 * D * C) := by
        have : 0 ≤ 2 * D * C := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hqC (sub_nonneg.2 hjJ)]
      have h2 : (J + 2 * D * C) / (j + 1 + 2 * D * C) = R / ((j + 1) / (2 * D) + C) := by
        rw [hR]
        field_simp
      exact h1.trans (h2.trans_le
        (div_le_div_of_nonneg_left hRpos.le (norm_pos_iff.2 hζ0) (hζ j hj).2))
    have h3 := sum_log_quotient_ge q J hJ
    have h4 : 2 * t * R = t / D * J + 2 * t * C := by
      rw [hR]
      field_simp
    rw [hK]
    linarith
  have hc : 0 < 1 - t / D := by
    rw [sub_pos, div_lt_one hD]
    exact htD
  have hlim : Tendsto (fun J : ℕ ↦ (J : ℝ) + q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hε : 0 < (1 - t / D) / (2 * (q + 1)) := by positivity
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hlim).def hε
  have hbig : ∀ᶠ J : ℕ in atTop, (1 - t / D) * q / 2 + K < (1 - t / D) / 2 * J :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hc)).eventually_gt_atTop _
  obtain ⟨J, hJlog, hJbig, hJ1⟩ := (hlog.and (hbig.and (eventually_ge_atTop 1))).exists
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  simp only [Function.comp, id_eq, Real.norm_eq_abs] at hJlog
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)),
    abs_of_nonneg (show (0 : ℝ) ≤ J + q by linarith)] at hJlog
  have h5 := mul_le_mul_of_nonneg_left hJlog (show (0 : ℝ) ≤ q + 1 by linarith)
  have h6 : (q + 1) * ((1 - t / D) / (2 * (q + 1)) * (J + q)) =
      (1 - t / D) / 2 * J + (1 - t / D) * q / 2 := by
    field_simp
  have := key J hJ1
  linarith

/-- A non-zero entire function does not vanish identically on the real line. -/
private theorem exists_ofReal_ne_zero (hf : Differentiable ℂ f) (h : f ≠ 0) :
    ∃ x : ℝ, f x ≠ 0 := by
  by_contra! hx
  have han : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun x hx ↦ by simpa using hx
    exact htend.frequently (Frequently.of_forall hx)
  have := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ 0) hfreq
  exact h (funext fun z ↦ this (mem_univ z))

/-! ## Zeros near a lattice -/

/-- A function of exponential type `π t`, bounded on `ℝ`, that vanishes on an injective sequence at
bounded distance from the lattice `ℤ / D`, `D > t`, is zero. -/
theorem eq_zero_of_forall_perturbed_lattice {L M : ℝ} (ht : 0 ≤ t) (htD : t < D)
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    {γ : ℤ → ℝ} (hinj : Function.Injective γ) (hγ : ∀ k, |γ k - k / D| ≤ L)
    (h0 : ∀ k, f (γ k) = 0) : f = 0 := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := exists_ofReal_ne_zero hf hne
  have hD : 0 < D := ht.trans_lt htD
  have hL : 0 ≤ L := (abs_nonneg _).trans (hγ 0)
  set e : ℕ → ℤ := fun j ↦ if j % 2 = 0 then -((j / 2 : ℕ) : ℤ) else (((j + 1) / 2 : ℕ) : ℤ)
    with he
  have heinj : Function.Injective e := fun a b hab ↦ by
    simp only [he] at hab
    split_ifs at hab <;> omega
  have heabs : ∀ j : ℕ, |((e j : ℤ) : ℝ)| ≤ (j + 1) / 2 := fun j ↦ by
    have h : 2 * |e j| ≤ (j : ℤ) + 1 := by
      simp only [he]
      split_ifs <;> rcases abs_cases (-((j / 2 : ℕ) : ℤ)) <;>
        rcases abs_cases (((j + 1) / 2 : ℕ) : ℤ) <;> omega
    have h' : (2 : ℝ) * |((e j : ℤ) : ℝ)| ≤ (j : ℝ) + 1 := by exact_mod_cast h
    linarith
  refine htD.not_ge (le_of_forall_exists_zeros (f := fun z ↦ f (z + x₀)) (C := L + |x₀|)
    (M := M) ht hD (by positivity) (hf.comp (differentiable_id.add_const _))
    (by simpa using hx₀) (fun z ↦ by simpa using hM (z + x₀)) fun J ↦
      ⟨fun j ↦ ((γ (e j) - x₀ : ℝ) : ℂ), fun a _ b _ hab ↦ ?_, fun j _ ↦ ⟨?_, ?_⟩⟩)
  · exact heinj (hinj (sub_left_injective (ofReal_injective hab)))
  · simp [h0]
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h1 := hγ (e j)
    have h2 : |((e j : ℤ) : ℝ) / D| ≤ (j + 1) / (2 * D) := by
      rw [abs_div, abs_of_pos hD, ← div_div]
      gcongr
      exact heabs j
    have h3 := abs_sub (γ (e j)) x₀
    have h4 := abs_sub_abs_le_abs_sub (γ (e j)) (((e j : ℤ) : ℝ) / D)
    linarith

/-- Beurling's inequality: if `t < D⁻_BN(Λ)`, then `sup_ℝ |f| ≤ K sup_Λ |f|` for the functions of
exponential type `π t` bounded on `ℝ`. -/
theorem exists_norm_le_mul_of_lt_bnLowerDensity (ht : 0 ≤ t) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal t < bnLowerDensity Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|)) →
      ∀ m : ℝ, (∀ a ∈ Λ, ‖f a‖ ≤ m) → ∀ x : ℝ, ‖f x‖ ≤ K * m := by
  obtain ⟨r, htr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  rw [← ENNReal.ofReal_coe_nnreal] at htr hr
  set D : ℝ := (r : ℝ)
  have htD : t < D := (ENNReal.ofReal_lt_ofReal_iff'.1 htr).1
  have hD : 0 < D := ht.trans_lt htD
  obtain ⟨L, -, henum⟩ := exists_enumeration_of_lt_bnLowerDensity hD hr
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  by_contra hcon
  have hbad : ∀ n : ℕ, ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
      (∀ z, ‖h z‖ ≤ Real.exp (Real.pi * t * |z.im|)) ∧ 1 / 2 ≤ ‖h 0‖ ∧
      ∃ γ : ℤ → ℝ, (∀ k, |γ k - k / D| ≤ L) ∧
        (∀ j k, j ≠ k → δ ≤ |γ j - γ k|) ∧ ∀ k, ‖h (γ k)‖ ≤ 1 / (n + 1) := by
    intro n
    obtain ⟨g, hg, ⟨M, hM⟩, m, hm, x, hx⟩ : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
        (∃ M : ℝ, ∀ z : ℂ, ‖g z‖ ≤ M * Real.exp (Real.pi * t * |z.im|)) ∧
        ∃ m : ℝ, (∀ a ∈ Λ, ‖g a‖ ≤ m) ∧ ∃ x : ℝ, (n + 1) * m < ‖g x‖ := by
      by_contra hc
      refine hcon ⟨n + 1, by positivity, fun g hg hM m hm x ↦ ?_⟩
      by_contra! hx
      exact hc ⟨g, hg, hM, m, hm, x, hx⟩
    have hm0 : 0 ≤ m := by
      obtain ⟨γ, -, hγ, -⟩ := henum 0
      exact (norm_nonneg _).trans (hm _ (hγ 0))
    have hreal : ∀ y : ℝ, ‖g y‖ ≤ M := fun y ↦ by simpa using hM y
    have hbdd : BddAbove (range fun y : ℝ ↦ ‖g y‖) := ⟨M, forall_mem_range.2 hreal⟩
    set S : ℝ := ⨆ y : ℝ, ‖g y‖
    have hle : ∀ y : ℝ, ‖g y‖ ≤ S := fun y ↦ le_ciSup hbdd y
    have hmS : (n + 1) * m < S := hx.trans_le (hle x)
    have hS0 : 0 < S := lt_of_le_of_lt (by positivity) hmS
    obtain ⟨y, hy⟩ : ∃ y : ℝ, S / 2 < ‖g y‖ := exists_lt_of_lt_ciSup (half_lt_self hS0)
    set k : ℂ → ℂ := fun z ↦ g (z + y) / S with hk
    have hkd : Differentiable ℂ k := (hg.comp (differentiable_id.add_const _)).div_const _
    have hnk : ∀ z, ‖k z‖ = ‖g (z + y)‖ / S := fun z ↦ by
      simp [hk, abs_of_pos hS0]
    have htype : ∀ z, ‖k z‖ ≤ M / S * Real.exp (Real.pi * t * |z.im|) := fun z ↦ by
      rw [hnk, div_mul_eq_mul_div]
      gcongr
      simpa using hM (z + y)
    have hkreal : ∀ u : ℝ, ‖k u‖ ≤ 1 := fun u ↦ by
      rw [hnk, div_le_one hS0, ← ofReal_add]
      exact hle _
    obtain ⟨γ, hγinj, hγΛ, hγ⟩ := henum y
    refine ⟨k, hkd, fun z ↦ ?_, ?_, γ, hγ, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simpa using norm_le_of_forall_real_le (by positivity) hkd htype hkreal z
    · rw [hnk, zero_add, le_div_iff₀ hS0]
      linarith
    · have := hsep _ (hγΛ i) _ (hγΛ j) fun h ↦ hij (hγinj (add_left_cancel h))
      rwa [add_sub_add_left_eq_sub] at this
    · rw [hnk, ← ofReal_add, add_comm, div_le_div_iff₀ hS0 (by positivity), one_mul]
      have := mul_le_mul_of_nonneg_right (hm _ (hγΛ i)) (show (0 : ℝ) ≤ n + 1 by positivity)
      linarith
  choose h hhd htype hh0 γ hγ hγsep hγsmall using hbad
  have hloc : TauCeti.IsLocallyBoundedOn h univ := by
    refine TauCeti.isLocallyBoundedOn_def.2 fun K _ hK ↦ ?_
    obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨Real.exp (Real.pi * t * ρ), fun n z hz ↦ (htype n z).trans ?_⟩
    have hz' : ‖z‖ ≤ ρ := by simpa using hρ hz
    gcongr
    exact (abs_im_le_norm z).trans hz'
  obtain ⟨φ, g, hφ, hg, hlim⟩ := TauCeti.montel isOpen_univ
    (fun n ↦ (hhd n).differentiableOn) hloc
  have hcpt : IsCompact (univ.pi fun k : ℤ ↦ Icc ((k : ℝ) / D - L) (k / D + L)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ n, γ (φ n) ∈ univ.pi fun k : ℤ ↦ Icc ((k : ℝ) / D - L) (k / D + L) := by
    refine fun n k _ ↦ ?_
    have := abs_le.1 (hγ (φ n) k)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, ψ, hψ, hγlim⟩ := hcpt.tendsto_subseq hmem
  rw [tendsto_pi_nhds] at hγlim
  have hcont : Continuous g := continuousOn_univ.1 hg.continuousOn
  have hlimψ : TendstoLocallyUniformly (fun n ↦ h (φ (ψ n))) g atTop := by
    have := tendstoLocallyUniformlyOn_univ.1 hlim
    exact fun u hu x ↦ let ⟨v, hv, hev⟩ := this u hu x
      ⟨v, hv, hψ.tendsto_atTop.eventually hev⟩
  have hcomp : ∀ (u : ℕ → ℂ) (z : ℂ), Tendsto u atTop (𝓝 z) →
      Tendsto (fun n ↦ h (φ (ψ n)) (u n)) atTop (𝓝 (g z)) := fun u z hu ↦
    tendsto_comp_of_locally_uniform_limit hcont.continuousAt hu
      (fun v hv ↦ hlimψ v hv z)
  have hptw : ∀ z, Tendsto (fun n ↦ h (φ (ψ n)) z) atTop (𝓝 (g z)) := fun z ↦
    hcomp _ z tendsto_const_nhds
  have hgtype : ∀ z, ‖g z‖ ≤ 1 * Real.exp (Real.pi * t * |z.im|) := fun z ↦ by
    rw [one_mul]
    exact le_of_tendsto' (hptw z).norm fun n ↦ htype _ z
  have hg0 : 1 / 2 ≤ ‖g 0‖ := ge_of_tendsto' (hptw 0).norm fun n ↦ hh0 _
  have hcinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    have hlimij := ((hγlim i).sub (hγlim j)).abs
    rw [hij, sub_self, abs_zero] at hlimij
    exact hδ.not_ge (ge_of_tendsto' hlimij fun n ↦ hγsep _ i j hne)
  have hc' : ∀ k, |c k - k / D| ≤ L := fun k ↦ by
    have := hc k (mem_univ _)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hzero : ∀ k, g (c k) = 0 := fun k ↦ by
    have h1 := (hcomp (fun n ↦ (γ (φ (ψ n)) k : ℂ)) (c k)
      ((continuous_ofReal.tendsto _).comp (hγlim k))).norm
    have h2 : Tendsto (fun n ↦ 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
    exact norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' h1 h2 fun n ↦ hγsmall _ k)
  have hgz := eq_zero_of_forall_perturbed_lattice ht htD (differentiableOn_univ.1 hg) hgtype
    hcinj hc' hzero
  rw [hgz] at hg0
  norm_num at hg0

/-- A weak form of the first half of Theorem 2.1, from Jensen's formula: if
`liminf n_Λ(r)/(2r) > τ`, then `Λ` is a uniqueness set for `PW_τ`. -/
theorem isUniquenessPW_of_lt_liminf (hτ : 0 ≤ τ)
    (h : ENNReal.ofReal τ <
      liminf (fun r : ℝ ↦ ((Λ ∩ Icc (-r) r).encard : ℝ≥0∞) / ENNReal.ofReal (2 * r)) atTop) :
    IsUniquenessPW τ Λ := by
  intro f hf h0
  by_cases hfin : ∀ r : ℝ, (Λ ∩ Icc (-r) r).Finite
  swap
  · obtain ⟨r, hr⟩ := not_forall.1 hfin
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hr isCompact_Icc
      (inter_subset_right (s := Λ))
    exact isUniquenessPW_of_accPt (hx.mono (principal_mono.2 inter_subset_left)) f hf h0
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := exists_ofReal_ne_zero hf.differentiable hne
  obtain ⟨d, hτd, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  rw [← ENNReal.ofReal_coe_nnreal] at hτd hd
  set D : ℝ := (d : ℝ)
  have htD : τ < D := (ENNReal.ofReal_lt_ofReal_iff'.1 hτd).1
  have hD : 0 < D := hτ.trans_lt htD
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hd)
  set r₀ : ℝ := max r₁ 1
  have hr₀pos : 0 < r₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcount : ∀ r, r₀ ≤ r → 2 * D * r ≤ (Λ ∩ Icc (-r) r).ncard := fun r hr ↦ by
    have hr0 : 0 < r := hr₀pos.trans_le hr
    have h1 := hr₁ r ((le_max_left _ _).trans hr)
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by simpa using hr0)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hD.le, ← (hfin r).cast_ncard_eq] at h1
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
    have h2 := (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
    linarith
  set C : ℝ := |x₀| + r₀ with hC
  have hzeros : ∀ J : ℕ, ∃ ζ : ℕ → ℂ, InjOn ζ (Iio J) ∧
      ∀ j < J, f (ζ j + x₀) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C := by
    intro J
    induction J with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ J ih =>
      obtain ⟨ζ, hinj, hζ⟩ := ih
      set ρ : ℝ := r₀ + (J + 1) / (2 * D) with hρ
      have hρ₀ : r₀ ≤ ρ := le_add_of_nonneg_right (by positivity)
      set s : ℝ := |x₀| + ρ with hs
      set S : Set ℂ := (fun a : ℝ ↦ ((a - x₀ : ℝ) : ℂ)) '' (Λ ∩ Icc (x₀ - s) (x₀ + s)) with hS
      have hfinS : (Λ ∩ Icc (x₀ - s) (x₀ + s)).Finite := by
        refine (hfin (|x₀| + s)).subset (inter_subset_inter_right _ (Icc_subset_Icc ?_ ?_))
        · linarith [neg_abs_le x₀]
        · linarith [le_abs_self x₀]
      have hbig : (Λ ∩ Icc (-ρ) ρ).ncard ≤ S.ncard := by
        rw [hS, ncard_image_of_injective _ fun a b hab ↦ sub_left_injective (ofReal_injective hab)]
        refine ncard_le_ncard (inter_subset_inter_right _ (Icc_subset_Icc ?_ ?_)) hfinS
        · linarith [le_abs_self x₀]
        · linarith [neg_abs_le x₀]
      have hJS : J < S.ncard := by
        have h1 := hcount ρ hρ₀
        have h2 : 2 * D * ρ = 2 * D * r₀ + J + 1 := by
          rw [hρ]
          field_simp
          ring
        have h3 : (J : ℝ) < (Λ ∩ Icc (-ρ) ρ).ncard := by
          have : 0 < 2 * D * r₀ := by positivity
          linarith
        exact lt_of_lt_of_le (by exact_mod_cast h3) hbig
      obtain ⟨w, hwS, hw⟩ : ∃ w ∈ S, w ∉ ζ '' Iio J := by
        refine Set.exists_mem_notMem_of_ncard_lt_ncard ?_ ((finite_Iio J).image ζ)
        refine lt_of_le_of_lt (ncard_image_le (finite_Iio J)) ?_
        rwa [Set.ncard_Iio_nat]
      refine ⟨Function.update ζ J w, ?_, fun j hj ↦ ?_⟩
      · have heq : EqOn (Function.update ζ J w) ζ (Iio J) := fun j hj ↦
          Function.update_of_ne (ne_of_lt hj) _ _
        have hIio : Iio (J + 1) = insert J (Iio J) := by
          ext j
          simp only [mem_Iio, mem_insert_iff]
          omega
        rw [hIio, injOn_insert (by simp), heq.image_eq, Function.update_self]
        exact ⟨hinj.congr heq.symm, hw⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · rw [Function.update_of_ne (ne_of_lt hj')]
          exact hζ j hj'
        · rw [Function.update_self]
          obtain ⟨a, ⟨haΛ, ha⟩, rfl⟩ := hwS
          refine ⟨by simpa using h0 a haΛ, ?_⟩
          rw [Complex.norm_real, Real.norm_eq_abs]
          have : |a - x₀| ≤ s := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
          rw [hC]
          linarith
  obtain ⟨M, hM⟩ := hf.exp_type
  exact htD.not_ge (le_of_forall_exists_zeros (f := fun z ↦ f (z + x₀)) (C := C) (M := M) hτ hD
    (by positivity) (hf.differentiable.comp (differentiable_id.add_const _))
    (by simpa using hx₀) (fun z ↦ by simpa using hM (z + x₀)) hzeros)

end DHM

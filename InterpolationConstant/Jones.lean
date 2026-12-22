/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import InterpolationConstant.Constant

/-!
# The adjusted formula of P. Jones

The interpolation formula of the paper and the bound `M(Z) ≤ e c_J(Z)` of Theorem 1.

## Implementation notes

The harmonicity of `U_n`, which the paper assumes, follows from `c_J(Z, g) < ∞` by Harnack's
inequality. `G_n` is obtained from a locally uniform limit of `exp (-∑ H_j)` (Montel) and a
holomorphic logarithm; no Hurwitz theorem is needed.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory InnerProductSpace UpperHalfPlane
open scoped ENNReal NNReal Topology ComplexConjugate

namespace CI

variable {ι : Type*} {Z : ι → ℂ}

/-- The map `z ↦ (z - x) / y`, for `a = x + i y` with `y > 0`, preserves the upper half-plane. -/
theorem toI_mem {a z : ℂ} (ha : 0 < a.im) (hz : z ∈ upperHalfPlaneSet) :
    toI a z ∈ upperHalfPlaneSet := by
  change 0 < (toI a z).im
  rw [toI, div_ofReal_im, sub_im, ofReal_im, sub_zero]
  exact div_pos hz ha

/-- `CI.toI a` sends `a` to `i`. -/
theorem toI_self {a : ℂ} (ha : 0 < a.im) : toI a a = I := by
  have h : a - (a.re : ℂ) = (a.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [toI, h, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 ha.ne')]

private lemma differentiable_toI (a : ℂ) : Differentiable ℂ (toI a) :=
  (differentiable_id.sub_const _).div_const _

/-- `u ((z - x) / y)` is harmonic in the upper half-plane if `u` is, for `a = x + i y` with `y > 0`.
-/
theorem harmonicOnNhd_comp_toI {u : ℂ → ℝ} (hu : HarmonicOnNhd u upperHalfPlaneSet) {a : ℂ}
    (ha : 0 < a.im) : HarmonicOnNhd (fun z ↦ u (toI a z)) upperHalfPlaneSet := by
  obtain ⟨G, hG, hGu⟩ := exists_re_eq hu
  intro z hz
  have hd : DifferentiableOn ℂ (fun x ↦ G (toI a x)) upperHalfPlaneSet :=
    hG.comp (differentiable_toI a).differentiableOn fun x hx ↦ toI_mem ha hx
  have hA : AnalyticAt ℂ (fun x ↦ G (toI a x)) z :=
    hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with x hx
  exact hGu _ (toI_mem ha hx)

/-- The lower Riemann sum of `∫₀^∞ e^{-t} dt` in the proof of Theorem 1. -/
theorem sum_mul_exp_neg_sum_le_one {κ : Type*} (S : Finset κ) (y t : κ → ℝ)
    (ht : ∀ j ∈ S, 0 ≤ t j) :
    ∑ j ∈ S, t j * Real.exp (-∑ k ∈ S with y k ≤ y j, t k) ≤ 1 := by
  classical
  suffices h : ∀ S : Finset κ, (∀ j ∈ S, 0 ≤ t j) →
      ∑ j ∈ S, t j * Real.exp (-∑ k ∈ S with y k ≤ y j, t k) ≤
        1 - Real.exp (-∑ k ∈ S, t k) from
    (h S ht).trans (sub_le_self _ (Real.exp_nonneg _))
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro ht
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image y hne
    have h1 : ∑ j ∈ S.erase j₀, t j * Real.exp (-∑ k ∈ S with y k ≤ y j, t k) ≤
        1 - Real.exp (-∑ k ∈ S.erase j₀, t k) := by
      refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
        (ih _ (Finset.erase_ssubset hj₀) fun j hj ↦ ht j (Finset.mem_of_mem_erase hj))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (ht j (Finset.mem_of_mem_erase hj))
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        fun k hk _ ↦ ht k (Finset.mem_filter.1 hk).1
    have hfil : (S.filter fun k ↦ y k ≤ y j₀) = S := Finset.filter_true_of_mem hmax
    rw [← Finset.sum_erase_add S _ hj₀, hfil, ← Finset.sum_erase_add S t hj₀]
    have h2 : t j₀ * Real.exp (-(∑ k ∈ S.erase j₀, t k + t j₀)) ≤
        Real.exp (-∑ k ∈ S.erase j₀, t k) -
          Real.exp (-(∑ k ∈ S.erase j₀, t k + t j₀)) := by
      have h3 : Real.exp (-∑ k ∈ S.erase j₀, t k) =
          Real.exp (t j₀) * Real.exp (-(∑ k ∈ S.erase j₀, t k + t j₀)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h4 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t j₀))
        (Real.exp_nonneg (-(∑ k ∈ S.erase j₀, t k + t j₀)))
      rw [h3]; linarith
    linarith

/-- The least harmonic majorant of `|g|` is nonnegative. -/
theorem IsLeastHarmonicMajorant.nonneg {g : ℂ → ℂ} {u : ℂ → ℝ} (h : IsLeastHarmonicMajorant g u)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : 0 ≤ u z :=
  (norm_nonneg _).trans (h.norm_le z hz)

/-- `u(i) ≥ 1` for the least harmonic majorant `u` of `|g|`, `g` admissible. -/
theorem IsAdmissible.one_le_apply_I {g : ℂ → ℂ} {u : ℂ → ℝ} (hg : IsAdmissible g u) : 1 ≤ u I := by
  simpa [hg.map_I] using hg.isLeast.norm_le I I_mem_upperHalfPlaneSet

/-- The numbers `|B_j(z_j)|` are positive when `c_J(Z, g)` is finite. -/
theorem blaschkeAt_pos_of_jonesConstOf_ne_top (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (j : ι) : 0 < blaschkeAt Z j (Z j) := by
  refine (blaschkeAt_nonneg Z j _).lt_of_ne fun h0 ↦ hc (top_unique ?_)
  refine le_trans ?_ (le_iSup _ j)
  refine le_trans ?_ (le_tsum _ ⟨j, le_rfl⟩)
  simp only [toI_self (hZ.im_pos j), ← h0, ENNReal.ofReal_zero]
  rw [ENNReal.div_zero (ENNReal.ofReal_pos.2 (one_pos.trans_le hg.one_le_apply_I)).ne']

/-- If `c_J(Z, g) < ∞`, the series `U_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|`
converges at `z_n`, with sum at most `c_J(Z, g)`. -/
theorem summable_and_tsum_le_jonesConstOf (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (n : ι) :
    Summable (fun j : {j // (Z j).im ≤ (Z n).im} ↦
        u (toI (Z j) (Z n)) / blaschkeAt Z j (Z j)) ∧
      ∑' j : {j // (Z j).im ≤ (Z n).im}, u (toI (Z j) (Z n)) / blaschkeAt Z j (Z j) ≤
        (jonesConstOf Z u).toReal := by
  set f : {j // (Z j).im ≤ (Z n).im} → ℝ :=
    fun j ↦ u (toI (Z j) (Z n)) / blaschkeAt Z j (Z j)
  have h0 : ∀ j, 0 ≤ f j := fun j ↦
    div_nonneg (hg.isLeast.nonneg (toI_mem (hZ.im_pos _) (hZ.im_pos n))) (blaschkeAt_nonneg _ _ _)
  have hle : ∑' j, ENNReal.ofReal (f j) ≤ jonesConstOf Z u := by
    unfold jonesConstOf
    refine le_iSup_of_le n (le_of_eq (tsum_congr fun j ↦ ?_))
    exact ENNReal.ofReal_div_of_pos (blaschkeAt_pos_of_jonesConstOf_ne_top hZ hg hc _)
  have hne : ∑' j, ENNReal.ofReal (f j) ≠ ∞ := ne_top_of_le_ne_top hc hle
  have hr : ∀ j, (ENNReal.ofReal (f j)).toReal = f j := fun j ↦ ENNReal.toReal_ofReal (h0 j)
  refine ⟨(ENNReal.summable_toReal hne).congr hr, ?_⟩
  have h := ENNReal.toReal_mono hc hle
  rwa [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top, tsum_congr hr] at h

/-- The function `G_n = U_n + i V_n`: if `c_J(Z, g) < ∞`, the series
`U_n(z) = ∑_{y_j ≤ y_n} u((z - x_j) / y_j) / |B_j(z_j)|` converges in the whole upper half-plane,
and its sum is the real part of a holomorphic function `G_n`. -/
theorem exists_re_hasSum [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) (n : ι) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
      HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
        u (toI (Z j) z) / blaschkeAt Z j (Z j)) (G z).re := by
  set v : {j // (Z j).im ≤ (Z n).im} → ℂ → ℝ :=
    fun j z ↦ u (toI (Z j) z) / blaschkeAt Z j (Z j) with hv
  have h0 : ∀ j, ∀ z ∈ upperHalfPlaneSet, 0 ≤ v j z := fun j z hz ↦
    div_nonneg (hg.isLeast.nonneg (toI_mem (hZ.im_pos _) hz)) (blaschkeAt_nonneg _ _ _)
  have hharm : ∀ j, HarmonicOnNhd (v j) upperHalfPlaneSet := by
    intro j z hz
    have h := (harmonicOnNhd_comp_toI hg.isLeast.harmonic (hZ.im_pos j) z hz).const_smul
      (c := (blaschkeAt Z j (Z j))⁻¹)
    have e : v j = (blaschkeAt Z j (Z j))⁻¹ • fun x ↦ u (toI (Z j) x) := by
      funext x
      simp [hv, div_eq_inv_mul]
    rwa [e]
  have hsum : ∀ z ∈ upperHalfPlaneSet, Summable fun j ↦ v j z := by
    intro z hz
    obtain ⟨C, _, hC⟩ := exists_harnack hz (hZ.im_pos n)
    exact Summable.of_nonneg_of_le (fun j ↦ h0 j z hz) (fun j ↦ hC _ (hharm j) (h0 j))
      ((summable_and_tsum_le_jonesConstOf hZ hg hc n).1.mul_left C)
  choose H hH hHv using fun j ↦ exists_re_eq (hharm j)
  obtain ⟨S, hS⟩ := exists_seq_tendsto
    (atTop : Filter (Finset {j // (Z j).im ≤ (Z n).im}))
  set E : ℕ → ℂ → ℂ := fun m z ↦ cexp (-∑ j ∈ S m, H j z) with hE
  have hEnorm : ∀ m, ∀ z ∈ upperHalfPlaneSet, ‖E m z‖ = Real.exp (-∑ j ∈ S m, v j z) := by
    intro m z hz
    simp only [hE, norm_exp, neg_re, re_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ hHv j z hz]
  have hEd : ∀ m, DifferentiableOn ℂ (E m) upperHalfPlaneSet := fun m ↦
    (DifferentiableOn.fun_sum fun j _ ↦ hH j).neg.cexp
  have hEle : ∀ m, ∀ z ∈ upperHalfPlaneSet, ‖E m z‖ ≤ 1 := fun m z hz ↦ by
    rw [hEnorm m z hz, Real.exp_le_one_iff, neg_nonpos]
    exact Finset.sum_nonneg fun j _ ↦ h0 j z hz
  obtain ⟨F, φ, hφ, hFd, _, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn hEd hEle
  have hF : ∀ z ∈ upperHalfPlaneSet, ‖F z‖ = Real.exp (-∑' j, v j z) := by
    intro z hz
    refine tendsto_nhds_unique (hlim.tendsto_at hz).norm ?_
    simp only [hEnorm _ z hz]
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((hsum z hz).hasSum.comp (hS.comp hφ.tendsto_atTop)).neg)
  obtain ⟨L, hLd, hL⟩ := exists_exp_eq hFd fun z hz h ↦ by
    have := hF z hz
    rw [h, norm_zero] at this
    exact (Real.exp_pos _).ne this
  refine ⟨-L, hLd.neg, fun z hz ↦ ?_⟩
  have h := hF z hz
  rw [← hL z hz, norm_exp, Real.exp_eq_exp] at h
  have e : ((-L) z).re = ∑' j, v j z := by simp [h]
  rw [e]
  exact (hsum z hz).hasSum

/-- The partial sums of the moduli of the terms of the interpolation formula are at most
`K e^{a c} / a`, with `c = c_J(Z, g)` and `|w_j| ≤ K`. -/
private lemma sum_norm_jonesTerm_le (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) {B G : ι → ℂ → ℂ}
    (hB : ∀ j, ∀ z ∈ upperHalfPlaneSet, ‖B j z‖ = blaschkeAt Z j z)
    (hG : ∀ n, ∀ z ∈ upperHalfPlaneSet, HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
      u (toI (Z j) z) / blaschkeAt Z j (Z j)) (G n z).re)
    {a K : ℝ} {w : ι → ℂ} (ha : 0 < a) (hK : 0 ≤ K) (hw : ∀ j, ‖w j‖ ≤ K)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (S : Finset ι) :
    ∑ j ∈ S, ‖w j * (B j z / B j (Z j)) * g (toI (Z j) z) *
      cexp (-a * (G j z - G j (Z j)))‖ ≤
      K * (Real.exp (a * (jonesConstOf Z u).toReal) / a) := by
  set c := (jonesConstOf Z u).toReal
  set t : ι → ℝ := fun j ↦ a * (u (toI (Z j) z) / blaschkeAt Z j (Z j)) with ht
  have ht0 : ∀ j, 0 ≤ t j := fun j ↦ mul_nonneg ha.le
    (div_nonneg (hg.isLeast.nonneg (toI_mem (hZ.im_pos _) hz)) (blaschkeAt_nonneg _ _ _))
  have key : ∀ j ∈ S, ‖w j * (B j z / B j (Z j)) * g (toI (Z j) z) *
      cexp (-a * (G j z - G j (Z j)))‖ ≤ K * (Real.exp (a * c) / a) *
        (t j * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k)) := by
    intro j _
    have hb := blaschkeAt_pos_of_jonesConstOf_ne_top hZ hg hc j
    have hGz : (G j (Z j)).re ≤ c := by
      rw [← (hG j (Z j) (hZ.im_pos j)).tsum_eq]
      exact (summable_and_tsum_le_jonesConstOf hZ hg hc j).2
    have hfil : ∑ k ∈ S with (Z k).im ≤ (Z j).im, t k ≤ a * (G j z).re := by
      have h := sum_le_hasSum (S.subtype fun k ↦ (Z k).im ≤ (Z j).im)
        (fun k _ ↦ div_nonneg (hg.isLeast.nonneg (toI_mem (hZ.im_pos _) hz))
          (blaschkeAt_nonneg _ _ _))
        (hG j z hz)
      rw [Finset.sum_subtype_eq_sum_filter
        (f := fun k ↦ u (toI (Z k) z) / blaschkeAt Z k (Z k))] at h
      rw [ht, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h ha.le
    have hexp : ‖cexp (-a * (G j z - G j (Z j)))‖ ≤
        Real.exp (a * c) * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k) := by
      rw [norm_exp, ← Real.exp_add, Real.exp_le_exp, neg_mul, neg_re, re_ofReal_mul, sub_re]
      have := mul_le_mul_of_nonneg_left hGz ha.le
      linarith
    have hBz : ‖B j z / B j (Z j)‖ ≤ 1 / blaschkeAt Z j (Z j) := by
      rw [norm_div, hB j z hz, hB j (Z j) (hZ.im_pos j)]
      exact div_le_div_of_nonneg_right (blaschkeAt_le_one hZ j hz) hb.le
    have hgz : ‖g (toI (Z j) z)‖ ≤ u (toI (Z j) z) :=
      hg.isLeast.norm_le _ (toI_mem (hZ.im_pos j) hz)
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖w j‖ * ‖B j z / B j (Z j)‖ * ‖g (toI (Z j) z)‖ * ‖cexp (-a * (G j z - G j (Z j)))‖
        ≤ K * (1 / blaschkeAt Z j (Z j)) * u (toI (Z j) z) *
          (Real.exp (a * c) * Real.exp (-∑ k ∈ S with (Z k).im ≤ (Z j).im, t k)) := by
          have hu := hg.isLeast.nonneg (toI_mem (hZ.im_pos j) hz)
          gcongr
          exact hw j
      _ = _ := by
          simp only [ht]
          field_simp
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (mul_nonneg hK (div_nonneg (Real.exp_nonneg _) ha.le))
    (sum_mul_exp_neg_sum_le_one S (fun k ↦ (Z k).im) t fun j _ ↦ ht0 j)

/-- The adjusted formula of P. Jones. If `c_J(Z, g) < ∞`, then there are holomorphic functions `B_j`
with `|B_j| = ∏_{k ≠ j} |(z - z_k) / (z - z̄_k)|` and `G_j` with real part `U_j`, such that for all
`a > 0` and all bounded sequences `w` the series
`f(z) = ∑_j w_j B_j(z) / B_j(z_j) g_j(z) exp (-a (G_j(z) - G_j(z_j)))`
converges absolutely to a holomorphic function with `f (z_j) = w_j` and
`|f| ≤ sup |w_j| exp (a c_J(Z, g)) / a`. -/
theorem jones_formula [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ} {u : ℂ → ℝ}
    (hg : IsAdmissible g u) (hc : jonesConstOf Z u ≠ ∞) :
    ∃ B G : ι → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (B j) upperHalfPlaneSet ∧
        ∀ z ∈ upperHalfPlaneSet, ‖B j z‖ = blaschkeAt Z j z) ∧
      (∀ n, DifferentiableOn ℂ (G n) upperHalfPlaneSet ∧ ∀ z ∈ upperHalfPlaneSet,
        HasSum (fun j : {j // (Z j).im ≤ (Z n).im} ↦
          u (toI (Z j) z) / blaschkeAt Z j (Z j)) (G n z).re) ∧
      ∀ (a : ℝ) (w : ι → ℂ) (K : ℝ), 0 < a → 0 ≤ K → (∀ j, ‖w j‖ ≤ K) →
        ∃ f : ℂ → ℂ, DifferentiableOn ℂ f upperHalfPlaneSet ∧
          (∀ z ∈ upperHalfPlaneSet, HasSum (fun j ↦ w j * (B j z / B j (Z j)) * g (toI (Z j) z) *
            cexp (-a * (G j z - G j (Z j)))) (f z)) ∧
          (∀ j, f (Z j) = w j) ∧
          ∀ z ∈ upperHalfPlaneSet, ‖f z‖ ≤ K * (Real.exp (a * (jonesConstOf Z u).toReal) / a) := by
  choose B hBd hB using fun j ↦ exists_norm_eq_blaschkeAt hZ j
  choose G hGd hG using fun n ↦ exists_re_hasSum hZ hg hc n
  refine ⟨B, G, fun j ↦ ⟨hBd j, hB j⟩, fun n ↦ ⟨hGd n, hG n⟩, fun a w K ha hK hw ↦ ?_⟩
  set T : ι → ℂ → ℂ := fun j z ↦ w j * (B j z / B j (Z j)) * g (toI (Z j) z) *
    cexp (-a * (G j z - G j (Z j))) with hT
  have hle : ∀ z ∈ upperHalfPlaneSet, ∀ S : Finset ι, ∑ j ∈ S, ‖T j z‖ ≤
      K * (Real.exp (a * (jonesConstOf Z u).toReal) / a) := fun z hz S ↦
    sum_norm_jonesTerm_le hZ hg hc hB hG ha hK hw hz S
  have hnorm : ∀ z ∈ upperHalfPlaneSet, Summable fun j ↦ ‖T j z‖ := fun z hz ↦
    summable_of_sum_le (fun _ ↦ norm_nonneg _) (hle z hz)
  have hS : ∀ z ∈ upperHalfPlaneSet, HasSum (fun j ↦ T j z) (∑' j, T j z) := fun z hz ↦
    (hnorm z hz).of_norm.hasSum
  have hTd : ∀ j, DifferentiableOn ℂ (T j) upperHalfPlaneSet := by
    intro j
    have h1 : DifferentiableOn ℂ (fun z ↦ g (toI (Z j) z)) upperHalfPlaneSet :=
      hg.differentiableOn.comp (differentiable_toI _).differentiableOn
        fun x hx ↦ toI_mem (hZ.im_pos j) hx
    exact ((((hBd j).div_const _).const_mul _).mul h1).mul
      (((hGd j).sub_const _).const_mul _).cexp
  obtain ⟨S, hSt⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  refine ⟨fun z ↦ ∑' j, T j z, ?_, hS, fun k ↦ ?_, fun z hz ↦ ?_⟩
  · refine differentiableOn_of_tendsto_of_norm_le (f := fun m z ↦ ∑ j ∈ S m, T j z)
      (C := K * (Real.exp (a * (jonesConstOf Z u).toReal) / a))
      (fun m ↦ DifferentiableOn.fun_sum fun j _ ↦ hTd j)
      (fun m z hz ↦ (norm_sum_le _ _).trans (hle z hz _))
      fun z hz ↦ (hS z hz).comp hSt
  · have hBk : B k (Z k) ≠ 0 := by
      rw [← norm_ne_zero_iff, hB k _ (hZ.im_pos k)]
      exact (blaschkeAt_pos_of_jonesConstOf_ne_top hZ hg hc k).ne'
    refine (hS _ (hZ.im_pos k)).unique ?_
    have e : T k (Z k) = w k := by
      simp [hT, div_self hBk, toI_self (hZ.im_pos k), hg.map_I]
    rw [← e]
    refine hasSum_single k fun j hj ↦ ?_
    have h0 : B j (Z k) = 0 := by
      rw [← norm_eq_zero, hB j _ (hZ.im_pos k), blaschkeAt_eq_zero Z hj.symm]
    simp [hT, h0]
  · exact (norm_tsum_le_tsum_norm (hnorm z hz)).trans
      (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) (hle z hz))

/-- The bound `M(Z) ≤ e c_J(Z, g)`. -/
theorem interpConst_le_exp_mul_jonesConstOf [Countable ι] (hZ : IsSequence Z) {g : ℂ → ℂ}
    {u : ℂ → ℝ} (hg : IsAdmissible g u) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConstOf Z u := by
  have he : ENNReal.ofReal (Real.exp 1) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
  rcases eq_or_ne (jonesConstOf Z u) ∞ with hc | hc
  · rw [hc, ENNReal.mul_top he]
    exact le_top
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
  · refine le_trans (interpConst_le (C := 0) fun w _ ↦ ?_) zero_le
    exact ⟨0, differentiableOn_const 0, by simp, fun j ↦ isEmptyElim j⟩
  have h1 : 1 ≤ jonesConstOf Z u := by
    refine le_trans ?_ (le_iSup _ k)
    refine le_trans ?_ (le_tsum _ ⟨k, le_rfl⟩)
    have hu := hg.one_le_apply_I
    simp only [toI_self (hZ.im_pos k)]
    rw [ENNReal.le_div_iff_mul_le (Or.inr (ENNReal.ofReal_pos.2 (one_pos.trans_le hu)).ne')
      (Or.inr ENNReal.ofReal_ne_top), one_mul]
    exact ENNReal.ofReal_le_ofReal
      ((blaschkeAt_le_one hZ k (hZ.im_pos k)).trans hu)
  set c := (jonesConstOf Z u).toReal with hcdef
  have hc1 : 1 ≤ c := by simpa using ENNReal.toReal_mono hc h1
  have hc0 : 0 < c := one_pos.trans_le hc1
  obtain ⟨B, G, _, _, hf⟩ := jones_formula hZ hg hc
  refine interpConst_le fun w hw ↦ ?_
  obtain ⟨f, hfd, _, hfi, hfb⟩ := hf (1 / c) w 1 (by positivity) zero_le_one hw
  refine ⟨f, hfd, fun z hz ↦ ?_, hfi⟩
  have hb : ‖f z‖ ≤ Real.exp 1 * c := by
    have h := hfb z hz
    rwa [← hcdef, one_div_mul_cancel hc0.ne', one_mul, div_div_eq_mul_div, div_one] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

/-- **Theorem 1**, the inequality (2): `M(Z) ≤ e c_J(Z)`. -/
theorem interpConst_le_exp_mul_jonesConst [Countable ι] (hZ : IsSequence Z) :
    interpConst Z ≤ ENNReal.ofReal (Real.exp 1) * jonesConst Z := by
  have he : ENNReal.ofReal (Real.exp 1) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos 1)).ne'
  simp only [jonesConst, ENNReal.mul_iInf_of_ne he ENNReal.ofReal_ne_top]
  exact le_iInf fun g ↦ le_iInf fun u ↦ le_iInf fun hg ↦
    interpConst_le_exp_mul_jonesConstOf hZ hg

end CI

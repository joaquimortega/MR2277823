/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Recursion
public import HarmonicMeasureDensities.WeightedSums

/-!
# Theorem 3.1

The uniform densities coincide with the densities defined by harmonic measure.

## Implementation notes

* Each of the four inequalities uses one of the four parts of the proof, which are statements about
  the centre `0` for all `δ`-separated sets (`HarmonicMeasureDensities.Recursion` and
  `HarmonicMeasureDensities.WeightedSums`). `harmonicMeasure_localChampagne_mob` moves the centre
  `z` to `0`, and `SepBy`, `UpperSum` and `LowerSum` are invariant under Möbius maps.
* `logInvHarmonicMeasure` has values in `[0, ∞]`; since the harmonic measure is positive for `r`
  close to `1`, uniformly in the centre, it is the real logarithm (`logInvHarmonicMeasure_eq`).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {α β C C' r : ℝ} {z : ℂ}

/-- If the harmonic measure is positive, `logInvHarmonicMeasure` is the real number
`log (1 / ω(z, ∂𝔻, Ω(Λ; z, r)))`. -/
theorem logInvHarmonicMeasure_eq {z : ℂ} {r : ℝ}
    (h : 0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1)) :
    logInvHarmonicMeasure Λ z r = ENNReal.ofReal
      (Real.log (1 / (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1))) := by
  set μ := harmonicMeasure (localChampagne Λ z r) z with hμ
  have htop : μ (sphere (0 : ℂ) 1) ≠ ∞ := by
    intro htop
    rw [measureReal_def, htop] at h
    simp at h
  have e : μ (sphere (0 : ℂ) 1) = ENNReal.ofReal (μ.real (sphere (0 : ℂ) 1)) :=
    (ENNReal.ofReal_toReal htop).symm
  rw [logInvHarmonicMeasure, ← hμ, e, ← ENNReal.ofReal_inv_of_pos h,
    ENNReal.log_ofReal_of_pos (inv_pos.2 h),
    EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
    one_div]

/-- `UpperSum` with a larger constant. -/
private theorem UpperSum.mono_const (h : UpperSum Λ β C) (hC : C ≤ C') : UpperSum Λ β C' :=
  fun z hz R hR F hF ↦ (h z hz R hR F hF).trans (by linarith)

/-- `LowerSum` with a larger constant. -/
private theorem LowerSum.mono_const (h : LowerSum Λ α C) (hC : C ≤ C') : LowerSum Λ α C' := by
  intro z hz R hR
  obtain ⟨F, hF, hle⟩ := h z hz R hR
  exact ⟨F, hF, le_trans (by linarith) hle⟩

/-- The harmonic measure in the definition of `D_h^±` is positive for `r` close to `1`, uniformly
in the centre. -/
theorem eventually_harmonicMeasure_localChampagne_pos (hΛ : IsSeparatedSeq Λ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ 𝔻,
      0 < (harmonicMeasure (localChampagne Λ z r) z).real (sphere (0 : ℂ) 1) := by
  set β := (upperDensity Λ).toReal + 1
  have hβ0 : 0 ≤ β := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hlt : upperDensity Λ < ENNReal.ofReal β := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt (upperDensity_lt_top hΛ).ne]
    exact lt_add_one _
  obtain ⟨C, hC, hU⟩ := exists_upperSum hlt
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨r₀, hr₀, H⟩ := exists_harmonicMeasure_ge hδ hδ1 hβ0 hC one_pos
  filter_upwards [Ioo_mem_nhdsLT (show max r₀ 0 < 1 from
    max_lt hr₀.2 one_pos)] with r hr z hz
  have hr' : r ∈ Ioo r₀ 1 := ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
  rw [harmonicMeasure_localChampagne_mob hΛ hz hr.2]
  exact (Real.exp_pos _).trans_le
    (H r hr' _ (hsep.image_mob hz) (hU.image_mob hΛ.subset hz))

/-- `D⁻(Λ) ≤ D_h⁻(Λ)`. -/
theorem lowerDensity_le_lowerHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ ≤ lowerHarmonicDensity Λ := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨α, hα, hcα, hαD⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  have hc' : c ≠ ∞ := hcα.ne_top
  have hε : 0 < α - c.toReal := sub_pos.2 ((ENNReal.lt_ofReal_iff_toReal_lt hc').1 hcα)
  obtain ⟨C, hC, hL⟩ := exists_lowerSum hαD
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨r₀, hr₀, H⟩ := exists_harmonicMeasure_le hδ hδ1 hα hC hε
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_harmonicMeasure_localChampagne_pos hΛ,
    Ioo_mem_nhdsLT hr₀.2] with r hpos hr
  refine le_iInf₂ fun z hz ↦ ?_
  rw [logInvHarmonicMeasure_eq (hpos z hz)]
  refine (ENNReal.ofReal_toReal hc').symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (le_log_one_div_iff (hpos z hz)).2 ?_
  rw [harmonicMeasure_localChampagne_mob hΛ hz hr.2]
  have := H r hr _ (hsep.image_mob hz) (hL.image_mob hΛ.subset hz)
  rwa [sub_sub_cancel] at this

/-- `D_h⁺(Λ) ≤ D⁺(Λ)`. -/
theorem upperHarmonicDensity_le_upperDensity (hΛ : IsSeparatedSeq Λ) :
    upperHarmonicDensity Λ ≤ upperDensity Λ := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨β', -, hDβ', hβ'c⟩ := ENNReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨β, hβ, hDβ, hββ'⟩ := ENNReal.lt_iff_exists_real_btwn.1 hDβ'
  have hε : 0 < β' - β := sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hββ').1
  obtain ⟨C, hC, hU⟩ := exists_upperSum hDβ
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨r₀, hr₀, H⟩ := exists_harmonicMeasure_ge hδ hδ1 hβ hC hε
  refine le_trans (limsup_le_of_le (by isBoundedDefault) ?_) hβ'c.le
  filter_upwards [eventually_harmonicMeasure_localChampagne_pos hΛ,
    Ioo_mem_nhdsLT hr₀.2] with r hpos hr
  refine iSup₂_le fun z hzΛ ↦ ?_
  have hz := hΛ.subset hzΛ
  rw [logInvHarmonicMeasure_eq (hpos z hz)]
  refine ENNReal.ofReal_le_ofReal ((log_one_div_le_iff (hpos z hz)).2 ?_)
  rw [harmonicMeasure_localChampagne_mob hΛ hz hr.2]
  have := H r hr _ (hsep.image_mob hz) (hU.image_mob hΛ.subset hz)
  rwa [add_sub_cancel] at this

/-- A condition on sums of Green functions at the centre `z`, moved to the origin. -/
private theorem sum_green_mob (hΛ : Λ ⊆ 𝔻) (hz : z ∈ 𝔻) (F : Finset ℂ)
    (hF : ∀ a ∈ F, a ∈ mob z '' Λ ∧ 1 / 2 < ‖a‖ ∧ ‖a‖ < r) :
    ∃ G : Finset ℂ, (∀ b ∈ G, b ∈ Λ ∧ 1 / 2 < rho b z ∧ rho b z < r) ∧
      ∑ a ∈ F, green a 0 = ∑ b ∈ G, green b z := by
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ by
    obtain ⟨b, hb, rfl⟩ := (hF a ha).1
    exact mob_mem hz (hΛ hb)
  refine ⟨F.image (mob z), fun b hb ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [rho_mob_self hz (hF𝔻 a ha)]
    refine ⟨?_, (hF a ha).2⟩
    obtain ⟨b, hb, hba⟩ := (hF a ha).1
    rwa [← hba, mob_mob hz (ball_subset_closedBall (hΛ hb))]
  · rw [Finset.sum_image ((mob_injOn hz).mono hF𝔻)]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [green, green, rho_mob_self hz (hF𝔻 a ha), rho_zero_right]

/-- `D_h⁻(Λ) ≤ D⁻(Λ)`. -/
theorem lowerHarmonicDensity_le_lowerDensity (hΛ : IsSeparatedSeq Λ) :
    lowerHarmonicDensity Λ ≤ lowerDensity Λ := by
  have htop : lowerDensity Λ < ∞ :=
    (lowerDensity_le_upperDensity Λ).trans_lt (upperDensity_lt_top hΛ)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set D := (lowerDensity Λ).toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDe : lowerDensity Λ = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop.ne).symm
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨η, hη, H⟩ := exists_harmonicMeasure_ge_of_center (B := D + 1) hδ hδ1 hε'
  set α := max 0 (D - η / 2) with hα
  have hαI : α ∈ Icc 0 (D + 1) := ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
  have hL : ∃ C : ℝ, 0 ≤ C ∧ LowerSum Λ α C := by
    rcases le_or_gt (D - η / 2) 0 with h | h
    · refine ⟨0, le_rfl, fun z _ R _ ↦ ⟨∅, by simp, ?_⟩⟩
      simp [hα, max_eq_left h]
    · refine exists_lowerSum ?_
      rw [hα, max_eq_right h.le, hDe, ENNReal.ofReal_lt_ofReal_iff']
      exact ⟨by linarith, by linarith⟩
  obtain ⟨C, hC, hL⟩ := hL
  have hlt : lowerDensity Λ < ENNReal.ofReal (D + η / 2) := by
    rw [hDe, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C₁, -, hfreq⟩ := exists_center_le hΛ hlt
  obtain ⟨r₀, hr₀, H⟩ := H α hαI (max C C₁) (hC.trans (le_max_left _ _))
  have hadd : ENNReal.ofReal (D + ε) = lowerDensity Λ + ε := by
    rw [ENNReal.ofReal_add hD0 hε'.le, ← hDe, ENNReal.ofReal_coe_nnreal]
  rw [← hadd]
  refine liminf_le_of_frequently_le' ?_
  refine (hfreq.and_eventually ((eventually_harmonicMeasure_localChampagne_pos hΛ).and
    (Ioo_mem_nhdsLT hr₀.2))).mono ?_
  rintro r ⟨⟨z, hz, hcen⟩, hpos, hr⟩
  refine (iInf₂_le z hz).trans ?_
  rw [logInvHarmonicMeasure_eq (hpos z hz)]
  refine ENNReal.ofReal_le_ofReal (le_trans (b := α + ε)
    ((log_one_div_le_iff (hpos z hz)).2 ?_) ?_)
  · rw [harmonicMeasure_localChampagne_mob hΛ hz hr.2]
    refine H r hr _ (hsep.image_mob hz)
      ((hL.mono_const (le_max_left _ _)).image_mob hΛ.subset hz) fun F hF ↦ ?_
    obtain ⟨G, hG, e⟩ := sum_green_mob hΛ.subset hz F hF
    have hl : 0 ≤ Real.log (1 / (1 - r)) :=
      log_one_div_one_sub_nonneg ⟨by linarith [hr.1, hr₀.1], hr.2⟩
    have hαη : D + η / 2 ≤ α + η := by linarith [le_max_right 0 (D - η / 2)]
    rw [e]
    exact (hcen G hG).trans (add_le_add (mul_le_mul_of_nonneg_right hαη hl) (le_max_right _ _))
  · have : α ≤ D := max_le hD0 (by linarith)
    linarith

/-- The fourth part of the proof, for a given `c < D⁺(Λ)`. -/
private theorem le_upperHarmonicDensity_of_lt (hΛ : IsSeparatedSeq Λ) {c : ℝ≥0∞}
    (hc : c < upperDensity Λ) : c ≤ upperHarmonicDensity Λ := by
  have htop : upperDensity Λ ≠ ∞ := (upperDensity_lt_top hΛ).ne
  have hc' : c ≠ ∞ := hc.ne_top
  set D := (upperDensity Λ).toReal
  have hDe : upperDensity Λ = ENNReal.ofReal D := (ENNReal.ofReal_toReal htop).symm
  have hcD : c.toReal < D := (ENNReal.toReal_lt_toReal hc' htop).2 hc
  have hD0 : 0 < D := ENNReal.toReal_nonneg.trans_lt hcD
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨η, hη, H⟩ := exists_harmonicMeasure_le_of_center (B := D + 1) hδ hδ1 (sub_pos.2 hcD)
  set β := D + min 1 (η / 2)
  have hm : 0 < min 1 (η / 2) := lt_min one_pos (half_pos hη)
  have hβI : β ∈ Icc 0 (D + 1) :=
    ⟨by linarith, add_le_add_right (min_le_left _ _) D⟩
  set β' := max (D - η / 2) (D / 2)
  have hβ'D : β' < D := max_lt (by linarith) (by linarith)
  have hββ' : β - η ≤ β' := by
    linarith [le_max_left (D - η / 2) (D / 2), min_le_right 1 (η / 2)]
  have hlt : upperDensity Λ < ENNReal.ofReal β := by
    rw [hDe, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨by linarith, by linarith⟩
  obtain ⟨C, hC, hU⟩ := exists_upperSum hlt
  have hlt' : ENNReal.ofReal β' < upperDensity Λ := by
    rw [hDe, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨hβ'D, hD0⟩
  obtain ⟨C₁, -, hfreq⟩ := exists_le_center hΛ hlt'
  obtain ⟨r₀, hr₀, H⟩ := H β hβI (max C C₁) (hC.trans (le_max_left _ _))
  refine le_limsup_of_frequently_le' ?_
  refine (hfreq.and_eventually ((eventually_harmonicMeasure_localChampagne_pos hΛ).and
    (Ioo_mem_nhdsLT hr₀.2))).mono ?_
  rintro r ⟨⟨b, hbΛ, F, hF, hsum⟩, hpos, hr⟩
  have hb := hΛ.subset hbΛ
  refine le_trans ?_ (le_iSup₂ b hbΛ)
  rw [logInvHarmonicMeasure_eq (hpos b hb)]
  refine (ENNReal.ofReal_toReal hc').symm.le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hω : (harmonicMeasure (localChampagne Λ b r) b).real (sphere (0 : ℂ) 1) ≤
      Real.exp (-(β - (D - c.toReal))) := by
    rw [harmonicMeasure_localChampagne_mob hΛ hb hr.2]
    refine H r hr _ (hsep.image_mob hb)
      ((hU.mono_const (le_max_left _ _)).image_mob hΛ.subset hb) ?_
    refine ⟨F.image (mob b), fun a ha ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      rw [norm_mob']
      exact ⟨mem_image_of_mem _ (hF x hx).1, (hF x hx).2⟩
    · have e : ∑ a ∈ F.image (mob b), green a 0 = ∑ x ∈ F, green x b := by
        rw [Finset.sum_image ((mob_injOn hb).mono fun x hx ↦ hΛ.subset (hF x hx).1)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [green, green, rho_zero_right, norm_mob']
      have hl : 0 ≤ Real.log (1 / (1 - r)) :=
        log_one_div_one_sub_nonneg ⟨by linarith [hr.1, hr₀.1], hr.2⟩
      rw [e]
      exact (sub_le_sub (mul_le_mul_of_nonneg_right hββ' hl) (le_max_right _ _)).trans hsum
  have := (le_log_one_div_iff (hpos b hb)).2 hω
  linarith

/-- `D⁺(Λ) ≤ D_h⁺(Λ)`. -/
theorem upperDensity_le_upperHarmonicDensity (hΛ : IsSeparatedSeq Λ) :
    upperDensity Λ ≤ upperHarmonicDensity Λ :=
  le_of_forall_lt_imp_le_of_dense fun _ hc ↦ le_upperHarmonicDensity_of_lt hΛ hc

/-- **Theorem 3.1** (p. 912). For a separated sequence `Λ` in `𝔻`,
`D⁻(Λ) = D_h⁻(Λ)` and `D⁺(Λ) = D_h⁺(Λ)`. -/
theorem theorem3_1 (hΛ : IsSeparatedSeq Λ) :
    lowerDensity Λ = lowerHarmonicDensity Λ ∧ upperDensity Λ = upperHarmonicDensity Λ :=
  ⟨le_antisymm (lowerDensity_le_lowerHarmonicDensity hΛ)
      (lowerHarmonicDensity_le_lowerDensity hΛ),
    le_antisymm (upperDensity_le_upperHarmonicDensity hΛ)
      (upperHarmonicDensity_le_upperDensity hΛ)⟩

end HMD

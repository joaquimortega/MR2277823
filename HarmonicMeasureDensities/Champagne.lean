/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Disc
public import HarmonicMeasureDensities.HarmonicMeasure
public import TauCeti.Analysis.PDE.Perron.ExteriorCone

/-!
# Champagne subdomains are Dirichlet domains

Topology of `𝔻 \ ⋃ D(a, r_a)`, the Dirichlet problem, and the harmonic measure of the exterior
boundary for finitely many bubbles.

## Implementation notes

* Connectedness: the annulus `{r_a < ρ(a, ·) < t}` around a bubble is taken with `t` the minimum of
  `ρ(a, ·)` on the compact set `closedBall 0 1 \ champagne (Λ \ {a}) r`.
* `harmonicMeasure_localChampagne_mob`: the radius `1 - r` of the bubbles is replaced by
  `min (1 - r) (1 / 2)`. It is the same domain, and the new radius is admissible also when there is
  no bubble and `r ≤ 0`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ S : Set ℂ} {r : ℂ → ℝ} {a z : ℂ} {c ε : ℝ}

/-- A point of the disk is in the champagne domain if it is in none of the bubbles. -/
theorem mem_champagne :
    z ∈ champagne Λ r ↔ z ∈ 𝔻 ∧ ∀ a ∈ Λ, r a < rho a z := by
  simp only [champagne, pdisk, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_and,
    not_le]
  exact and_congr_right fun hz ↦ forall₂_congr fun a _ ↦ ⟨fun h ↦ h hz, fun h _ ↦ h⟩

/-- Champagne domains are bounded. -/
theorem isBounded_champagne (Λ : Set ℂ) (r : ℂ → ℝ) :
    Bornology.IsBounded (champagne Λ r) :=
  isBounded_ball.subset sdiff_subset

/-- The closure of a champagne domain is contained in the closed disk. -/
theorem closure_champagne_subset (Λ : Set ℂ) (r : ℂ → ℝ) :
    closure (champagne Λ r) ⊆ closedBall 0 1 :=
  closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall

/-- Only finitely many bubbles meet a compact subdisk. -/
private theorem finite_bubbles_meeting (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr : ∀ a ∈ Λ, r a ≤ c) {s : ℝ} (hs : s < 1) :
    {a | a ∈ Λ ∧ (pdisk a (r a) ∩ closedBall 0 s).Nonempty}.Finite := by
  refine (hΛ.finite_inter_closedBall (s := 1 - (1 - s) * ((1 - c) / 2)) ?_).subset ?_
  · have : 0 < (1 - s) * ((1 - c) / 2) := mul_pos (by linarith) (by linarith)
    linarith
  rintro a ⟨ha, w, ⟨hw, hwa⟩, hws⟩
  refine ⟨ha, mem_closedBall_zero_iff.2 ?_⟩
  have hρ : rho w a ≤ c := by
    rw [rho_comm]
    exact hwa.trans (hr a ha)
  have h := one_sub_norm_mul_half_le hw (hΛ.subset ha) hρ hc.le
  have h2 : (1 - s) * ((1 - c) / 2) ≤ (1 - ‖w‖) * ((1 - c) / 2) :=
    mul_le_mul_of_nonneg_right (by linarith [mem_closedBall_zero_iff.1 hws]) (by linarith)
  linarith

/-- Champagne domains are open. -/
theorem isOpen_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsOpen (champagne Λ r) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (mem_champagne.1 hz).1
  set s := (1 + ‖z‖) / 2 with hs
  have hs1 : s < 1 := by linarith
  have hfin := finite_bubbles_meeting hΛ hc hr hs1
  have hcl : IsClosed (⋃ a ∈ {a | a ∈ Λ ∧ (pdisk a (r a) ∩ closedBall 0 s).Nonempty},
      pdisk a (r a)) :=
    hfin.isClosed_biUnion fun a ha ↦ isClosed_pdisk (hΛ.subset ha.1) ((hr a ha.1).trans_lt hc)
  have hzs : z ∈ ball (0 : ℂ) s := mem_ball_zero_iff.2 (by linarith)
  refine mem_of_superset ((isOpen_ball.sdiff hcl).mem_nhds ⟨hzs, ?_⟩) ?_
  · simp only [mem_iUnion, not_exists]
    exact fun a ha h ↦ hz.2 (mem_biUnion ha.1 h)
  · rintro w ⟨hw, hwn⟩
    refine ⟨ball_subset_ball hs1.le hw, fun h ↦ hwn ?_⟩
    obtain ⟨a, ha, hwa⟩ := mem_iUnion₂.1 h
    exact mem_biUnion (x := a) ⟨ha, w, hwa, ball_subset_closedBall hw⟩ hwa

/-- In the closure of a champagne domain the distance to a centre is at least the radius. -/
theorem le_rho_of_mem_closure (hΛ : Λ ⊆ 𝔻) (ha : a ∈ Λ)
    (hz : z ∈ closure (champagne Λ r)) : r a ≤ rho a z := by
  have hcl : IsClosed (closedBall (0 : ℂ) 1 ∩ rho a ⁻¹' Ici (r a)) :=
    (continuousOn_rho (hΛ ha)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
  have hsub : champagne Λ r ⊆ closedBall (0 : ℂ) 1 ∩ rho a ⁻¹' Ici (r a) := fun w hw ↦
    ⟨ball_subset_closedBall (mem_champagne.1 hw).1, ((mem_champagne.1 hw).2 a ha).le⟩
  exact (closure_minimal hsub hcl hz).2

/-- The centres of the bubbles are not in the champagne domain. -/
theorem champagne_subset_sdiff (ha : a ∈ Λ) (hr : 0 < r a) : champagne Λ r ⊆ 𝔻 \ {a} := by
  refine fun w hw ↦ ⟨(mem_champagne.1 hw).1, fun h ↦ ?_⟩
  have := (mem_champagne.1 hw).2 a ha
  rw [mem_singleton_iff.1 h, rho_self] at this
  exact hr.not_gt this

/-- The centres of the bubbles are not in the closure of the champagne domain. -/
theorem closure_champagne_subset_sdiff (hΛ : Λ ⊆ 𝔻) (ha : a ∈ Λ) (hr : 0 < r a) :
    closure (champagne Λ r) ⊆ closedBall 0 1 \ {a} := by
  refine fun w hw ↦ ⟨closure_champagne_subset Λ r hw, fun h ↦ ?_⟩
  have := le_rho_of_mem_closure hΛ ha hw
  rw [mem_singleton_iff.1 h, rho_self] at this
  exact hr.not_ge this

/-- A boundary point is on the unit circle or on the boundary of a bubble. -/
theorem mem_frontier_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hz : z ∈ frontier (champagne Λ r)) :
    z ∈ sphere (0 : ℂ) 1 ∨ z ∈ 𝔻 ∧ ∃ a ∈ Λ, rho a z = r a := by
  rw [(isOpen_champagne hΛ hc hr).frontier_eq] at hz
  obtain ⟨hzc, hzn⟩ := hz
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_champagne_subset Λ r hzc)
  rcases hz1.eq_or_lt with h | h
  · exact Or.inl (mem_sphere_zero_iff_norm.2 h)
  have hzD : z ∈ 𝔻 := mem_ball_zero_iff.2 h
  obtain ⟨a, ha, har⟩ : ∃ a ∈ Λ, rho a z ≤ r a := by
    by_contra! hcon
    exact hzn (mem_champagne.2 ⟨hzD, hcon⟩)
  exact Or.inr ⟨hzD, a, ha, har.antisymm (le_rho_of_mem_closure hΛ.subset ha hzc)⟩

/-- **Champagne domains are Dirichlet domains** (p. 907): they satisfy the exterior cone
condition. -/
theorem isDirichletDomain_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) :
    IsDirichletDomain (champagne Λ r) := by
  intro g hg
  have hopen := isOpen_champagne hΛ hc hr
  refine TauCeti.exists_harmonicOnNhd_continuousOn_closure_eqOn_frontier_of_exterior_cone
    hopen (isBounded_champagne Λ r) (fun ξ hξ ↦ ?_) hg
  rcases mem_frontier_champagne hΛ hc hr hξ with h1 | ⟨hξD, a, ha, haξ⟩
  · have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 h1
    refine ⟨ξ, hξ1, 0, one_pos, 1, one_pos, fun x hx _ ↦ ?_⟩
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 (mem_champagne.1 hx).1
    have h2 := real_inner_le_norm ξ x
    rw [hξ1, one_mul] at h2
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hξ1]
    linarith
  · have haD := hΛ.subset ha
    have hr1 : r a < 1 := (hr a ha).trans_lt hc
    have hdisk := pdisk_eq_closedBall haD (hr0 a ha).le hr1
    set p : ℂ := (((1 - r a ^ 2) / (1 - r a ^ 2 * ‖a‖ ^ 2) : ℝ) : ℂ) * a
    set R : ℝ := r a * (1 - ‖a‖ ^ 2) / (1 - r a ^ 2 * ‖a‖ ^ 2)
    have hR : 0 < R := by
      have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 haD
      have h2 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
      have h3 : r a ^ 2 < 1 := by nlinarith [hr0 a ha]
      have h4 : r a ^ 2 * ‖a‖ ^ 2 < 1 := by
        nlinarith [sq_nonneg ‖a‖, sq_nonneg (r a)]
      exact div_pos (mul_pos (hr0 a ha) (by linarith)) (by linarith)
    have hout : ∀ x ∈ champagne Λ r, R < dist x p := by
      intro x hx
      by_contra! hcon
      have hxa : x ∈ pdisk a (r a) := hdisk ▸ mem_closedBall.2 hcon
      exact hx.2 (mem_biUnion ha hxa)
    have hξp : dist ξ p ≤ R := mem_closedBall.1 (hdisk ▸ ⟨hξD, haξ.le⟩)
    rcases eq_or_ne ξ p with h | h
    · refine ⟨1, norm_one, 1 / 2, by norm_num, R, hR, fun x hx hxξ ↦ ?_⟩
      rw [h] at hxξ
      exact absurd (hout x hx) (not_lt.2 hxξ.le)
    set d := ‖p - ξ‖ with hd
    have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
    have hdR : d ≤ R := by rwa [hd, ← dist_eq_norm, dist_comm]
    refine ⟨d⁻¹ • (p - ξ), ?_, 1 / 2, by norm_num, d, hd0, fun x hx hxξ ↦ ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, ← hd, inv_mul_cancel₀ hd0.ne']
    by_contra! hcon
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ hd0] at hcon
    rw [dist_eq_norm] at hxξ
    have h2 : ‖x - p‖ ^ 2 = ‖x - ξ‖ ^ 2 - 2 * inner ℝ (p - ξ) (x - ξ) + d ^ 2 := by
      rw [show x - p = (x - ξ) - (p - ξ) by ring, norm_sub_sq_real, real_inner_comm]
    have h3 : ‖x - p‖ ^ 2 ≤ d ^ 2 := by nlinarith [norm_nonneg (x - ξ)]
    have h4 : ‖x - p‖ ≤ d := le_of_sq_le_sq h3 hd0.le
    have h5 := hout x hx
    rw [dist_eq_norm] at h5
    linarith

/-- The pseudohyperbolic annulus `{s < ρ(a, ·) < t}` of the disk. -/
private def annulus (a : ℂ) (s t : ℝ) : Set ℂ :=
  {w | w ∈ 𝔻 ∧ s < rho a w ∧ rho a w < t}

/-- The pseudohyperbolic annuli are nonempty and connected. -/
private theorem nonempty_isPreconnected_annulus (ha : a ∈ 𝔻) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ 1) :
    (annulus a s t).Nonempty ∧ IsPreconnected (annulus a s t) := by
  set f : ℝ × ℝ → ℂ := fun p ↦ p.1 * Complex.exp (p.2 * I)
  set A : Set ℂ := f '' (Ioo s t ×ˢ univ)
  have hf : Continuous f := by fun_prop
  have hA : A = {w | s < ‖w‖ ∧ ‖w‖ < t} := by
    ext w
    constructor
    · rintro ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩
      have : ‖f (x, θ)‖ = x := by
        simp [f, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (hs.trans hx.1.le)]
      rw [mem_ofPred_eq, this]
      exact hx
    · intro hw
      exact ⟨(‖w‖, arg w), ⟨hw, mem_univ _⟩, norm_mul_exp_arg_mul_I w⟩
  have hA1 : A ⊆ closedBall (0 : ℂ) 1 := by
    rw [hA]
    exact fun w hw ↦ mem_closedBall_zero_iff.2 (hw.2.le.trans ht)
  have himg : annulus a s t = mob a '' A := by
    ext v
    constructor
    · rintro ⟨hv, h⟩
      refine ⟨mob a v, ?_, mob_mob ha (ball_subset_closedBall hv)⟩
      rw [hA, mem_ofPred_eq, norm_mob]
      exact h
    · rintro ⟨w, hw, rfl⟩
      rw [hA] at hw
      have hwD : w ∈ 𝔻 := mem_ball_zero_iff.2 (hw.2.trans_le ht)
      refine ⟨mob_mem ha hwD, ?_⟩
      rw [← norm_mob, mob_mob ha (ball_subset_closedBall hwD)]
      exact hw
  have hne : A.Nonempty :=
    ((nonempty_Ioo.2 hst).prod univ_nonempty).image f
  have hconn : IsPreconnected A :=
    (isPreconnected_Ioo.prod isPreconnected_univ).image f hf.continuousOn
  rw [himg]
  exact ⟨hne.image _, hconn.image _ fun w hw ↦
    (analyticAt_mob ha (hA1 hw)).continuousAt.continuousWithinAt⟩

/-- Around each bubble there is an annulus contained in the champagne domain. -/
private theorem exists_annulus_subset (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr : ∀ a ∈ Λ, r a ≤ c) (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (r a)) (ha : a ∈ Λ) :
    ∃ t, r a < t ∧ t ≤ 1 ∧ annulus a (r a) t ⊆ champagne Λ r := by
  have haD := hΛ.subset ha
  have hΛ' : IsSeparatedSeq (Λ \ {a}) := by
    obtain ⟨δ, hδ, h⟩ := hΛ.separated
    exact ⟨sdiff_subset.trans hΛ.subset, δ, hδ, fun x hx y hy ↦ h x hx.1 y hy.1⟩
  have hopen := isOpen_champagne hΛ' hc fun b hb ↦ hr b hb.1
  set K := closedBall (0 : ℂ) 1 \ champagne (Λ \ {a}) r
  have hK : IsCompact K := IsCompact.diff (isCompact_closedBall _ _) hopen
  have h1K : (1 : ℂ) ∈ K :=
    ⟨by simp, fun h ↦ by simpa using (mem_champagne.1 h).1⟩
  have hgt : ∀ w ∈ K, r a < rho a w := by
    rintro w ⟨hw, hwn⟩
    rcases (mem_closedBall_zero_iff.1 hw).eq_or_lt with h | h
    · rw [rho_eq_one_of_mem_sphere haD (mem_sphere_zero_iff_norm.2 h)]
      exact (hr a ha).trans_lt hc
    have hwD : w ∈ 𝔻 := mem_ball_zero_iff.2 h
    obtain ⟨b, hb, hbr⟩ : ∃ b ∈ Λ \ {a}, rho b w ≤ r b := by
      by_contra! h'
      exact hwn (mem_champagne.2 ⟨hwD, h'⟩)
    by_contra! hcon
    exact disjoint_left.1 (hd ha hb.1 (Ne.symm hb.2)) ⟨hwD, hcon⟩ ⟨hwD, hbr⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨1, h1K⟩
    ((continuousOn_rho haD).mono sdiff_subset)
  refine ⟨rho a m, hgt m hm, rho_le_one haD hm.1, fun w hw ↦ mem_champagne.2 ⟨hw.1, ?_⟩⟩
  intro b hb
  rcases eq_or_ne b a with rfl | hne
  · exact hw.2.1
  have hwΩ : w ∈ champagne (Λ \ {a}) r := by
    by_contra h
    exact (isMinOn_iff.1 hmin w ⟨ball_subset_closedBall hw.1, h⟩).not_gt hw.2.2
  exact (mem_champagne.1 hwΩ).2 b ⟨hb, hne⟩

/-- If the bubbles are pairwise disjoint, the champagne domain is connected. -/
theorem isPreconnected_champagne (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c)
    (hd : Λ.PairwiseDisjoint fun a ↦ pdisk a (r a)) :
    IsPreconnected (champagne Λ r) := by
  intro V W hV hW hVW hneV hneW
  by_contra hcon
  have hopen := isOpen_champagne hΛ hc hr
  have key : ∀ a ∈ Λ, ∃ t, r a < t ∧ (annulus a (r a) t).Nonempty ∧
      annulus a (r a) t ⊆ champagne Λ r ∧
      (annulus a (r a) t ⊆ V ∨ annulus a (r a) t ⊆ W) := by
    intro a ha
    obtain ⟨t, hrt, ht1, hsub⟩ := exists_annulus_subset hΛ hc hr hd ha
    have haD := hΛ.subset ha
    obtain ⟨hne, hconn⟩ := nonempty_isPreconnected_annulus haD (hr0 a ha).le hrt ht1
    refine ⟨t, hrt, hne, hsub, ?_⟩
    refine isPreconnected_iff_subset_of_disjoint.1 hconn V W hV hW (hsub.trans hVW) ?_
    exact subset_empty_iff.1 fun w hw ↦ hcon ⟨w, hsub hw.1, hw.2⟩
  choose! t hrt hne hsub hVor using key
  let B : ℂ → Set ℂ := fun a ↦ 𝔻 ∩ rho a ⁻¹' Iio (t a)
  have hB : ∀ a ∈ Λ, IsOpen (B a) := fun a ha ↦
    ((continuousOn_rho (hΛ.subset ha)).mono ball_subset_closedBall).isOpen_inter_preimage
      isOpen_ball isOpen_Iio
  let U : Set ℂ → Set ℂ := fun X ↦
    (champagne Λ r ∩ X) ∪ ⋃ a ∈ {a | a ∈ Λ ∧ annulus a (r a) (t a) ⊆ X}, B a
  have hU : ∀ X, IsOpen X → IsOpen (U X) := fun X hX ↦
    (hopen.inter hX).union (isOpen_biUnion fun a ha ↦ hB a ha.1)
  have hmem : ∀ X, ∀ w ∈ champagne Λ r, w ∈ U X → w ∈ X := by
    rintro X w hw (h | h)
    · exact h.2
    · obtain ⟨a, ⟨ha, haX⟩, hwa⟩ := mem_iUnion₂.1 h
      exact haX ⟨hwa.1, (mem_champagne.1 hw).2 a ha, hwa.2⟩
  have hbub : ∀ X, ∀ b ∈ Λ, ∀ w ∈ pdisk b (r b), w ∈ U X → annulus b (r b) (t b) ⊆ X := by
    rintro X b hb w hwb (h | h)
    · exact absurd (mem_biUnion hb hwb) h.1.2
    · obtain ⟨a, ⟨ha, haX⟩, hwa⟩ := mem_iUnion₂.1 h
      rcases le_or_gt (rho a w) (r a) with hle | hlt
      · have : a = b := by
          by_contra hab
          exact disjoint_left.1 (hd ha hb hab) ⟨hwa.1, hle⟩ hwb
        exact this ▸ haX
      · exact absurd (mem_biUnion hb hwb) (hsub a ha ⟨hwa.1, hlt, hwa.2⟩).2
  have hcover : 𝔻 ⊆ U V ∪ U W := by
    intro w hw
    by_cases hwΩ : w ∈ champagne Λ r
    · exact (hVW hwΩ).imp (fun h ↦ Or.inl ⟨hwΩ, h⟩) fun h ↦ Or.inl ⟨hwΩ, h⟩
    obtain ⟨a, ha, har⟩ : ∃ a ∈ Λ, rho a w ≤ r a := by
      by_contra! h
      exact hwΩ (mem_champagne.2 ⟨hw, h⟩)
    have hwB : w ∈ B a := ⟨hw, har.trans_lt (hrt a ha)⟩
    exact (hVor a ha).imp (fun h ↦ Or.inr (mem_biUnion (x := a) ⟨ha, h⟩ hwB))
      fun h ↦ Or.inr (mem_biUnion (x := a) ⟨ha, h⟩ hwB)
  have hne' : ∀ X, (champagne Λ r ∩ X).Nonempty → (𝔻 ∩ U X).Nonempty :=
    fun X ⟨w, hw⟩ ↦ ⟨w, (mem_champagne.1 hw.1).1, Or.inl hw⟩
  obtain ⟨w, hwD, hwV, hwW⟩ := (convex_ball (0 : ℂ) 1).isPreconnected (U V) (U W) (hU V hV)
    (hU W hW) hcover (hne' V hneV) (hne' W hneW)
  by_cases hwΩ : w ∈ champagne Λ r
  · exact hcon ⟨w, hwΩ, hmem V w hwΩ hwV, hmem W w hwΩ hwW⟩
  obtain ⟨b, hb, hbr⟩ : ∃ b ∈ Λ, rho b w ≤ r b := by
    by_contra! h
    exact hwΩ (mem_champagne.2 ⟨hwD, h⟩)
  obtain ⟨v, hv⟩ := hne b hb
  exact hcon ⟨v, hsub b hb hv, hbub V b hb w ⟨hwD, hbr⟩ hwV hv,
    hbub W b hb w ⟨hwD, hbr⟩ hwW hv⟩

/-- A finite subset of the disk is a separated sequence. -/
theorem isSeparatedSeq_of_finite (hS : S.Finite) (hSD : S ⊆ 𝔻) : IsSeparatedSeq S := by
  refine ⟨hSD, ?_⟩
  set T := (fun p : ℂ × ℂ ↦ rho p.1 p.2) '' S.offDiag
  rcases T.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha b hb hab ↦ ?_⟩
    have : rho a b ∈ T := ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩
    simp [h] at this
  obtain ⟨m, ⟨p, hp, rfl⟩, hmin⟩ := T.exists_min_image id (hS.offDiag.image _) h
  refine ⟨_, rho_pos (hSD hp.1) (ball_subset_closedBall (hSD hp.2.1)) hp.2.2,
    fun a ha b hb hab ↦ ?_⟩
  exact hmin _ ⟨(a, b), ⟨ha, hb, hab⟩, rfl⟩

/-- For finitely many bubbles the harmonic measure of the exterior boundary is a classical
solution of the Dirichlet problem. -/
theorem exists_outer_solution (hS : S.Finite) (hSD : S ⊆ 𝔻) (hr0 : ∀ a ∈ S, 0 < r a)
    (hr1 : ∀ a ∈ S, r a < 1) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (champagne S r) ∧ ContinuousOn u (closure (champagne S r)) ∧
      (∀ z ∈ closure (champagne S r), 0 ≤ u z ∧ u z ≤ 1) ∧
      (∀ z ∈ closure (champagne S r), z ∈ sphere (0 : ℂ) 1 → u z = 1) ∧
      (∀ z ∈ closure (champagne S r), ∀ a ∈ S, rho a z = r a → u z = 0) ∧
      ∀ z ∈ champagne S r, (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1) = u z := by
  obtain ⟨c, hc, hr⟩ : ∃ c < 1, ∀ a ∈ S, r a ≤ c := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image r hS h
    exact ⟨r m, hr1 m hm, hmax⟩
  have hsep := isSeparatedSeq_of_finite hS hSD
  have hopen := isOpen_champagne hsep hc hr
  have hb := isBounded_champagne S r
  have hD := isDirichletDomain_champagne hsep hc hr0 hr
  set g : ℂ → ℝ := fun z ↦ if ‖z‖ = 1 then 1 else 0
  set K := ⋃ a ∈ S, pdisk a (r a)
  have hK : IsClosed K :=
    hS.isClosed_biUnion fun a ha ↦ isClosed_pdisk (hSD ha) (hr1 a ha)
  have hKD : K ⊆ 𝔻 := iUnion₂_subset fun a _ w hw ↦ hw.1
  have hg : ContinuousOn g (frontier (champagne S r)) := by
    intro z hz
    rcases mem_frontier_champagne hsep hc hr hz with h | ⟨hzD, -⟩
    · have hzK : z ∉ K := fun h' ↦ by
        have := mem_ball_zero_iff.1 (hKD h')
        rw [mem_sphere_zero_iff_norm] at h
        linarith
      have hev : ∀ᶠ w in 𝓝[frontier (champagne S r)] z, g w = 1 := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hzK)] with w hw hwK
        rcases mem_frontier_champagne hsep hc hr hw with h1 | ⟨hwD, b, hb, hbw⟩
        · exact ite_eq_left (mem_sphere_zero_iff_norm.1 h1)
        · have hwp : w ∈ pdisk b (r b) := ⟨hwD, hbw.le⟩
          exact absurd (mem_biUnion hb hwp) hwK
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (ite_eq_left (mem_sphere_zero_iff_norm.1 h))
    · have hev : ∀ᶠ w in 𝓝[frontier (champagne S r)] z, g w = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hzD)] with w hw
        exact ite_eq_right (mem_ball_zero_iff.1 hw).ne
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (ite_eq_right (mem_ball_zero_iff.1 hzD).ne)
  obtain ⟨u, hu, huc, hug⟩ := hD g hg
  have hfr : ∀ z ∈ closure (champagne S r), z ∉ champagne S r →
      z ∈ frontier (champagne S r) := fun z hz hzn ↦ by
    rw [hopen.frontier_eq]
    exact ⟨hz, hzn⟩
  have hg01 : ∀ w, 0 ≤ g w ∧ g w ≤ 1 := fun w ↦ by
    by_cases h : ‖w‖ = 1 <;> simp [g, h]
  have hconst : ∀ k : ℝ, HarmonicOnNhd (fun _ : ℂ ↦ k) (champagne S r) :=
    fun k _ _ ↦ harmonicAt_const k
  have h01 : ∀ z ∈ closure (champagne S r), 0 ≤ u z ∧ u z ≤ 1 := fun z hz ↦
    ⟨le_of_le_frontier hopen hb (hconst 0) continuousOn_const hu huc
        (fun w hw ↦ hug hw ▸ (hg01 w).1) z hz,
      le_of_le_frontier hopen hb hu huc (hconst 1) continuousOn_const
        (fun w hw ↦ hug hw ▸ (hg01 w).2) z hz⟩
  have hcirc : ∀ z ∈ closure (champagne S r), z ∈ sphere (0 : ℂ) 1 → u z = 1 := by
    intro z hz h
    rw [mem_sphere_zero_iff_norm] at h
    have hzn : z ∉ champagne S r := fun h' ↦ by
      have := mem_ball_zero_iff.1 (mem_champagne.1 h').1
      linarith
    rw [hug (hfr z hz hzn)]
    exact ite_eq_left h
  have hbub : ∀ z ∈ closure (champagne S r), ∀ a ∈ S, rho a z = r a → u z = 0 := by
    intro z hz a ha haz
    have hzn : z ∉ champagne S r := fun h' ↦ ((mem_champagne.1 h').2 a ha).ne' haz
    rw [hug (hfr z hz hzn)]
    refine ite_eq_right fun h ↦ ?_
    rw [rho_eq_one_of_mem_sphere (hSD ha) (mem_sphere_zero_iff_norm.2 h)] at haz
    exact (hr1 a ha).ne' haz
  refine ⟨u, hu, huc, h01, hcirc, hbub, fun z hz ↦ ?_⟩
  have hcl : ∀ w ∈ frontier (champagne S r), w ∈ closure (champagne S r) :=
    fun w hw ↦ frontier_subset_closure hw
  refine le_antisymm ?_ ?_
  · exact harmonicMeasure_le hopen hb hD hz isClosed_sphere.measurableSet hu huc
      (fun w hw ↦ (h01 w (hcl w hw)).1) fun w hw h ↦ (hcirc w (hcl w hw) h).ge
  · refine le_harmonicMeasure hopen hb hD hz isClosed_sphere.measurableSet hu huc
      (fun w hw ↦ (h01 w (hcl w hw)).2) fun w hw h ↦ ?_
    rcases mem_frontier_champagne hsep hc hr hw with h1 | ⟨-, a, ha, haw⟩
    · exact absurd h1 h
    · exact (hbub w (hcl w hw) a ha haw).le

/-- Removing bubbles increases the harmonic measure of the exterior boundary. -/
theorem harmonicMeasure_champagne_mono (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hS : S.Finite) (hSΛ : S ⊆ Λ)
    (hz : z ∈ champagne Λ r) :
    (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1) ≤
      (harmonicMeasure (champagne S r) z).real (sphere (0 : ℂ) 1) := by
  have hr1 : ∀ a ∈ S, r a < 1 := fun a ha ↦ (hr a (hSΛ ha)).trans_lt hc
  obtain ⟨u, hu, huc, h01, hcirc, -, heq⟩ := exists_outer_solution hS
    (hSΛ.trans hΛ.subset) (fun a ha ↦ hr0 a (hSΛ ha)) hr1
  have hsub : champagne Λ r ⊆ champagne S r := fun w hw ↦
    mem_champagne.2 ⟨(mem_champagne.1 hw).1, fun a ha ↦ (mem_champagne.1 hw).2 a (hSΛ ha)⟩
  have hzS := hsub hz
  rw [heq z hzS]
  have hcl : ∀ w ∈ frontier (champagne Λ r), w ∈ closure (champagne S r) :=
    fun w hw ↦ closure_mono hsub (frontier_subset_closure hw)
  exact harmonicMeasure_le (isOpen_champagne hΛ hc hr) (isBounded_champagne Λ r)
    (isDirichletDomain_champagne hΛ hc hr0 hr) hz isClosed_sphere.measurableSet
    (hu.mono hsub) (huc.mono (closure_mono hsub)) (fun w hw ↦ (h01 w (hcl w hw)).1)
    fun w hw h ↦ (hcirc w (hcl w hw) h).ge

/-- The function `G_a / log (1 / r_a)`: it is harmonic in the champagne domain, continuous and
nonnegative on its closure, and equal to `1` on the boundary of the bubble of `a`. -/
private theorem exists_bubble_solution (hΛ : Λ ⊆ 𝔻) (ha : a ∈ Λ) (hr0 : 0 < r a)
    (hr1 : r a < 1) :
    ∃ u : ℂ → ℝ, HarmonicOnNhd u (champagne Λ r) ∧ ContinuousOn u (closure (champagne Λ r)) ∧
      (∀ w ∈ closure (champagne Λ r), 0 ≤ u w) ∧ (∀ w, rho a w = r a → u w = 1) ∧
      ∀ w, u w = green a w / Real.log (1 / r a) := by
  have haD := hΛ ha
  have hlog : 0 < Real.log (1 / r a) := Real.log_pos (one_lt_one_div hr0 hr1)
  have hcl := closure_champagne_subset_sdiff hΛ ha hr0
  refine ⟨fun w ↦ (Real.log (1 / r a))⁻¹ • green a w,
    fun w hw ↦ (harmonicOnNhd_green haD w (champagne_subset_sdiff ha hr0 hw)).const_smul,
    ((continuousOn_green haD).mono hcl).const_smul (Real.log (1 / r a))⁻¹,
    fun w hw ↦ smul_nonneg (inv_nonneg.2 hlog.le) (green_nonneg haD (hcl hw).1),
    fun w hw ↦ ?_, fun w ↦ inv_mul_eq_div _ _⟩
  have : green a w = Real.log (1 / r a) := by rw [green, hw, one_div, Real.log_inv]
  simp only [this, smul_eq_mul, inv_mul_cancel₀ hlog.ne']

/-- The union bound `1 - ω(z, ∂𝔻, Ω) ≤ ∑ log (1 / ρ(a, z)) / log (1 / r_a)` of p. 908. -/
theorem one_sub_harmonicMeasure_champagne_le (hΛ : IsSeparatedSeq Λ) (hc : c < 1)
    (hr0 : ∀ a ∈ Λ, 0 < r a) (hr : ∀ a ∈ Λ, r a ≤ c) (hz : z ∈ champagne Λ r) :
    ENNReal.ofReal (1 - (harmonicMeasure (champagne Λ r) z).real (sphere (0 : ℂ) 1)) ≤
      ∑' a : Λ, ENNReal.ofReal (green a z / Real.log (1 / r a)) := by
  have hopen := isOpen_champagne hΛ hc hr
  have hb := isBounded_champagne Λ r
  have hD := isDirichletDomain_champagne hΛ hc hr0 hr
  have hμ := isHarmonicMeasure_harmonicMeasure hopen hb hD hz
  have := hμ.isProbabilityMeasure
  set μ := harmonicMeasure (champagne Λ r) z
  have : Countable Λ := hΛ.countable.to_subtype
  set A : Λ → Set ℂ := fun a ↦ {w | w ∈ 𝔻 ∧ rho a w = r a}
  have hAm : ∀ a, MeasurableSet (A a) := fun a ↦ by
    have hm : Measurable (rho a) := by
      unfold rho
      fun_prop
    exact measurableSet_ball.inter (hm (measurableSet_singleton _))
  have hsub : (sphere (0 : ℂ) 1)ᶜ ⊆ (⋃ a, A a) ∪ (frontier (champagne Λ r))ᶜ := by
    intro w hw
    by_cases hwf : w ∈ frontier (champagne Λ r)
    · rcases mem_frontier_champagne hΛ hc hr hwf with h | ⟨hwD, a, ha, haw⟩
      · exact absurd h hw
      · exact Or.inl (mem_iUnion.2 ⟨⟨a, ha⟩, hwD, haw⟩)
    · exact Or.inr hwf
  have hA : ∀ a : Λ, μ (A a) ≤ ENNReal.ofReal (green a z / Real.log (1 / r a)) := by
    rintro ⟨a, ha⟩
    obtain ⟨u, hu, huc, hu0, hu1, huz⟩ :=
      exists_bubble_solution hΛ.subset ha (hr0 a ha) ((hr a ha).trans_lt hc)
    rw [← ofReal_measureReal, ← huz]
    exact ENNReal.ofReal_le_ofReal (harmonicMeasure_le hopen hb hD hz (hAm _) hu huc
      (fun w hw ↦ hu0 w (frontier_subset_closure hw)) fun w _ h ↦ (hu1 w h.2).ge)
  have h1 : 1 - μ.real (sphere (0 : ℂ) 1) = μ.real (sphere (0 : ℂ) 1)ᶜ :=
    (probReal_compl_eq_one_sub isClosed_sphere.measurableSet).symm
  rw [h1, ofReal_measureReal]
  calc μ (sphere (0 : ℂ) 1)ᶜ ≤ μ ((⋃ a, A a) ∪ (frontier (champagne Λ r))ᶜ) := measure_mono hsub
    _ ≤ μ (⋃ a, A a) + μ (frontier (champagne Λ r))ᶜ := measure_union_le _ _
    _ = μ (⋃ a, A a) := by rw [hμ.measure_compl_frontier, add_zero]
    _ ≤ ∑' a, μ (A a) := measure_iUnion_le _
    _ ≤ _ := tsum_le_tsum hA

/-- A harmonic function composed with a holomorphic map is harmonic. -/
private theorem harmonicAt_comp_analyticAt {u : ℂ → ℝ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hu : HarmonicOnNhd u U) (hz : f z ∈ U) (hf : AnalyticAt ℂ f z) : HarmonicAt (u ∘ f) z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU _ hz
  obtain ⟨F, hF, hFu⟩ := (hu.mono hball).exists_analyticOnNhd_ball_re_eq
  have h : HarmonicAt (fun w ↦ (F (f w)).re) z :=
    ((hF _ (mem_ball_self hR)).comp hf).harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).1 h
  filter_upwards [hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)] with w hw
  exact hFu hw

/-- **Conformal invariance** (used on p. 916 and later): the centre of `Ω(Λ; z, r)` can be moved
to `0`. -/
theorem harmonicMeasure_localChampagne_mob (hΛ : IsSeparatedSeq Λ) (hz : z ∈ 𝔻) {t : ℝ}
    (ht1 : t < 1) :
    (harmonicMeasure (localChampagne Λ z t) z).real (sphere (0 : ℂ) 1) =
      (harmonicMeasure (localChampagne (mob z '' Λ) 0 t) 0).real (sphere (0 : ℂ) 1) := by
  set Λ₁ := {a | a ∈ Λ ∧ 1 / 2 < rho a z ∧ rho a z < t}
  set ρ₀ : ℝ := min (1 - t) (1 / 2)
  have hρpos : 0 < ρ₀ := lt_min (by linarith) (by norm_num)
  have hρhalf : ρ₀ ≤ 1 / 2 := min_le_right _ _
  have hρ1 : ρ₀ < 1 := hρhalf.trans_lt (by norm_num)
  have hrad : ∀ T : Set ℂ, (∀ b ∈ T, ∃ a ∈ Λ₁, True) →
      champagne T (fun _ ↦ 1 - t) = champagne T fun _ ↦ ρ₀ := by
    intro T hT
    rcases T.eq_empty_or_nonempty with h | ⟨b, hb⟩
    · simp [champagne, h]
    obtain ⟨a, ha, -⟩ := hT b hb
    have : ρ₀ = 1 - t := min_eq_left (by linarith [ha.2.1.trans ha.2.2])
    rw [this]
  have h0 : ∀ b : ℂ, rho b 0 = ‖b‖ := rho_zero_right
  have himg : {b | b ∈ mob z '' Λ ∧ 1 / 2 < rho b 0 ∧ rho b 0 < t} = mob z '' Λ₁ := by
    ext b
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, h⟩
      rw [h0, norm_mob'] at h
      exact ⟨a, ⟨ha, h⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, ha.1, rfl⟩, ?_⟩
      rw [h0, norm_mob']
      exact ha.2
  have e1 : localChampagne Λ z t = champagne Λ₁ fun _ ↦ ρ₀ :=
    hrad Λ₁ fun b hb ↦ ⟨b, hb, trivial⟩
  have e2 : localChampagne (mob z '' Λ) 0 t = champagne (mob z '' Λ₁) fun _ ↦ ρ₀ := by
    rw [localChampagne, himg]
    exact hrad _ fun b ⟨a, ha, _⟩ ↦ ⟨a, ha, trivial⟩
  rw [e1, e2]
  have hfin : Λ₁.Finite :=
    (hΛ.finite_setOf_rho_lt hz ht1).subset fun a ha ↦ ⟨ha.1, ha.2.2⟩
  have hsub : Λ₁ ⊆ 𝔻 := fun a ha ↦ hΛ.subset ha.1
  have hsub' : mob z '' Λ₁ ⊆ 𝔻 := by
    rintro _ ⟨a, ha, rfl⟩
    exact mob_mem hz (hsub ha)
  have hzΩ : z ∈ champagne Λ₁ fun _ ↦ ρ₀ :=
    mem_champagne.2 ⟨hz, fun a ha ↦ hρhalf.trans_lt ha.2.1⟩
  have h0Ω : (0 : ℂ) ∈ champagne (mob z '' Λ₁) fun _ ↦ ρ₀ := by
    refine mem_champagne.2 ⟨mem_ball_self one_pos, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rw [h0, norm_mob']
    exact hρhalf.trans_lt ha.2.1
  obtain ⟨u, hu, huc, h01, hcirc, hbub, heq⟩ := exists_outer_solution (r := fun _ ↦ ρ₀) hfin hsub
    (fun _ _ ↦ hρpos) fun _ _ ↦ hρ1
  rw [heq z hzΩ]
  have hsep' := isSeparatedSeq_of_finite (hfin.image (mob z)) hsub'
  have hr' : ∀ a ∈ mob z '' Λ₁, (fun _ : ℂ ↦ ρ₀) a ≤ ρ₀ := fun _ _ ↦ le_rfl
  have hopen' := isOpen_champagne hsep' hρ1 hr'
  have hb' := isBounded_champagne (mob z '' Λ₁) fun _ ↦ ρ₀
  have hD' := isDirichletDomain_champagne hsep' hρ1 (fun _ _ ↦ hρpos) hr'
  set Ω' := champagne (mob z '' Λ₁) fun _ ↦ ρ₀
  have hmaps : MapsTo (mob z) Ω' (champagne Λ₁ fun _ ↦ ρ₀) := by
    intro w hw
    have hwD := (mem_champagne.1 hw).1
    refine mem_champagne.2 ⟨mob_mem hz hwD, fun a ha ↦ ?_⟩
    have h := (mem_champagne.1 hw).2 _ (mem_image_of_mem (mob z) ha)
    rwa [rho_mob_left hz (hsub ha) hwD] at h
  have hclball : closure Ω' ⊆ closedBall 0 1 := closure_champagne_subset _ _
  have hcont : ContinuousOn (mob z) (closure Ω') := fun w hw ↦
    (analyticAt_mob hz (hclball hw)).continuousAt.continuousWithinAt
  have hmapsc : MapsTo (mob z) (closure Ω') (closure (champagne Λ₁ fun _ ↦ ρ₀)) :=
    fun w hw ↦ closure_mono hmaps.image_subset (hcont.image_closure (mem_image_of_mem _ hw))
  set v : ℂ → ℝ := u ∘ mob z
  have hv : HarmonicOnNhd v Ω' := fun w hw ↦
    harmonicAt_comp_analyticAt (isOpen_champagne (isSeparatedSeq_of_finite hfin hsub) hρ1
      fun _ _ ↦ le_rfl) hu (hmaps hw)
      (analyticAt_mob hz (ball_subset_closedBall (mem_champagne.1 hw).1))
  have hvc : ContinuousOn v (closure Ω') := huc.comp hcont hmapsc
  have hcl : ∀ w ∈ frontier Ω', w ∈ closure Ω' := fun w hw ↦ frontier_subset_closure hw
  have hcirc' : ∀ w ∈ closure Ω', w ∈ sphere (0 : ℂ) 1 → v w = 1 := fun w hw h ↦ by
    refine hcirc _ (hmapsc hw) ?_
    rw [mem_sphere_zero_iff_norm, norm_mob]
    exact rho_eq_one_of_mem_sphere hz h
  have hbub' : ∀ w ∈ frontier Ω', w ∉ sphere (0 : ℂ) 1 → v w = 0 := by
    intro w hw h
    rcases mem_frontier_champagne hsep' hρ1 hr' hw with h1 | ⟨hwD, _, ⟨a, ha, rfl⟩, haw⟩
    · exact absurd h1 h
    refine hbub _ (hmapsc (hcl w hw)) a ha ?_
    rw [← haw, rho_mob_left hz (hsub ha) hwD]
  have hv0 : v 0 = u z := by simp [v]
  rw [← hv0]
  refine le_antisymm ?_ ?_
  · refine le_harmonicMeasure hopen' hb' hD' h0Ω isClosed_sphere.measurableSet hv hvc
      (fun w hw ↦ (h01 _ (hmapsc (hcl w hw))).2) fun w hw h ↦ (hbub' w hw h).le
  · exact harmonicMeasure_le hopen' hb' hD' h0Ω isClosed_sphere.measurableSet hv hvc
      (fun w hw ↦ (h01 _ (hmapsc (hcl w hw))).1) fun w hw h ↦ (hcirc' w (hcl w hw) h).ge

/-- **Formula (2.3)** (p. 908): `ω(0, ∂D(a, s), 𝔻 \ D(a, s)) = log |a| / log s`. -/
theorem harmonicMeasure_single_bubble (ha : a ∈ 𝔻) {s : ℝ} (hs : 0 < s) (hsa : s < ‖a‖) :
    (harmonicMeasure (𝔻 \ pdisk a s) 0).real (frontier (pdisk a s)) =
      Real.log ‖a‖ / Real.log s := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hs1 : s < 1 := hsa.trans ha1
  have hΩ : 𝔻 \ pdisk a s = champagne {a} fun _ ↦ s := by simp [champagne]
  have hsep : IsSeparatedSeq {a} :=
    isSeparatedSeq_of_finite (finite_singleton a) (singleton_subset_iff.2 ha)
  have hr : ∀ b ∈ ({a} : Set ℂ), (fun _ : ℂ ↦ s) b ≤ s := fun _ _ ↦ le_rfl
  have hopen := isOpen_champagne hsep hs1 hr
  have hb := isBounded_champagne {a} fun _ ↦ s
  have hD := isDirichletDomain_champagne hsep hs1 (fun _ _ ↦ hs) hr
  have h0 : (0 : ℂ) ∈ champagne {a} fun _ ↦ s := by
    refine mem_champagne.2 ⟨mem_ball_self one_pos, fun b hb ↦ ?_⟩
    rw [mem_singleton_iff.1 hb, rho_zero_right]
    exact hsa
  rw [hΩ]
  set Ω := champagne {a} fun _ ↦ s
  set A := frontier (pdisk a s)
  have hclosed := isClosed_pdisk ha hs1
  have hAsub : A ⊆ pdisk a s := hclosed.frontier_subset
  obtain ⟨u, hu, huc, hu0, hone, huz⟩ :=
    exists_bubble_solution hsep.subset (mem_singleton a) (r := fun _ ↦ s) hs hs1
  have hzero : ∀ w ∈ sphere (0 : ℂ) 1, u w = 0 := fun w hw ↦ by
    rw [huz, green_eq_zero_of_mem_sphere ha hw, zero_div]
  have hmain : (harmonicMeasure Ω 0).real A = u 0 := by
    refine le_antisymm ?_ ?_
    · refine harmonicMeasure_le hopen hb hD h0 isClosed_frontier.measurableSet hu huc
        (fun w hw ↦ hu0 w (frontier_subset_closure hw)) fun w hw h ↦ ?_
      rcases mem_frontier_champagne hsep hs1 hr hw with h1 | ⟨-, b, hb, hbw⟩
      · have := mem_ball_zero_iff.1 (hAsub h).1
        rw [mem_sphere_zero_iff_norm] at h1
        linarith
      · rw [mem_singleton_iff.1 hb] at hbw
        exact (hone w hbw).ge
    · refine le_harmonicMeasure hopen hb hD h0 isClosed_frontier.measurableSet hu huc
        (fun w hw ↦ ?_) fun w hw h ↦ ?_
      · rcases mem_frontier_champagne hsep hs1 hr hw with h1 | ⟨-, b, hb, hbw⟩
        · rw [hzero w h1]
          exact zero_le_one
        · rw [mem_singleton_iff.1 hb] at hbw
          exact (hone w hbw).le
      · rcases mem_frontier_champagne hsep hs1 hr hw with h1 | ⟨hwD, b, hb, hbw⟩
        · exact (hzero w h1).le
        rw [mem_singleton_iff.1 hb] at hbw
        refine absurd ?_ h
        have hwp : w ∈ pdisk a s := ⟨hwD, hbw.le⟩
        have hwc : w ∈ closure (pdisk a s)ᶜ :=
          closure_mono (show Ω ⊆ (pdisk a s)ᶜ from
            fun x hx hxp ↦ hx.2 (mem_biUnion (mem_singleton a) hxp)) (frontier_subset_closure hw)
        change w ∈ frontier (pdisk a s)
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hwp, hwc⟩
  rw [hmain, huz, green, rho_zero_right, one_div, Real.log_inv, neg_div_neg_eq]

end HMD

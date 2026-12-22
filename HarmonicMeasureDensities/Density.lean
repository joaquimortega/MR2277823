/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Sums
public import TauCeti.Analysis.PDE.Harnack.Planar
public import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Uniform densities and sums of Green functions

The densities are used through two inequalities that are invariant under Möbius maps
(`HMD.UpperSum`, `HMD.LowerSum`). They give two-sided estimates of `∑ log (1 / ρ(a, z))` over the
points of an annulus, with constants that depend only on the parameters.

## Implementation notes

* `UpperSum` and `LowerSum` are stated with finite sets of points of `Λ`. The lower bounds of the
  densities follow from them with `ENNReal.ofReal`, without summability of the series.
* `exists_sum_annulus_of_cover` compares areas: the Euclidean disks that describe the
  pseudohyperbolic disks of a covering have to cover the annulus `1 - 2h ≤ |w| ≤ 1 - h`.
* The estimates over an annulus are proved first on a circle and moved to the disk inside it by the
  maximum principle (`le_of_harmonic_of_le_sphere`).
* `exists_le_center` finds centres in `Λ`. Its proof has three steps: a point near a zero where the
  sum over the other zeros is large (`exists_near_point`, by the maximum principle), Harnack's
  inequality to pass to the zero (`exists_center_sum`), and the removal of the points with
  `ρ ≤ 1/2` or `ρ ≥ r` (`exists_sum_cut`).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate

namespace HMD

variable {Λ : Set ℂ} {α β δ C₀ : ℝ}

/-- `∑_{ρ(a, z) < R} (1 - ρ(a, z)) ≤ β log (1 / (1 - R)) + C` for all `z ∈ 𝔻` and `R < 1`. -/
def UpperSum (Λ : Set ℂ) (β C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) →
    ∑ a ∈ F, (1 - rho a z) ≤ β * Real.log (1 / (1 - R)) + C

/-- `∑_{ρ(a, z) < R} (1 - ρ(a, z)) ≥ α log (1 / (1 - R)) - C` for all `z ∈ 𝔻` and `R < 1`. -/
def LowerSum (Λ : Set ℂ) (α C : ℝ) : Prop :=
  ∀ z ∈ 𝔻, ∀ R ∈ Ico (0 : ℝ) 1, ∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < R) ∧
    α * Real.log (1 / (1 - R)) - C ≤ ∑ a ∈ F, (1 - rho a z)

/-! ## Invariance under Möbius maps -/

/-- `UpperSum` is invariant under Möbius maps. -/
theorem UpperSum.image_mob (h : UpperSum Λ β C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    UpperSum (mob b '' Λ) β C₀ := by
  intro z hz R hR F hF
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 ∧ mob b a ∈ Λ := by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := (hF a ha).1
    exact ⟨mob_mem hb (hΛ hc), by rwa [mob_mob hb (ball_subset_closedBall (hΛ hc))]⟩
  have hρ : ∀ a ∈ F, rho (mob b a) (mob b z) = rho a z := fun a ha ↦
    rho_mob_mob hb (hF𝔻 a ha).1 hz
  have key := h (mob b z) (mob_mem hb hz) R hR (F.image (mob b)) fun c hc ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(hF𝔻 a ha).2, (hρ a ha).trans_lt (hF a ha).2⟩
  rw [Finset.sum_image ((mob_injOn hb).mono fun a ha ↦ (hF𝔻 a ha).1)] at key
  exact (Finset.sum_congr rfl fun a ha ↦ by rw [hρ a ha]).trans_le key

/-- `LowerSum` is invariant under Möbius maps. -/
theorem LowerSum.image_mob (h : LowerSum Λ α C₀) (hΛ : Λ ⊆ 𝔻) {b : ℂ} (hb : b ∈ 𝔻) :
    LowerSum (mob b '' Λ) α C₀ := by
  intro z hz R hR
  obtain ⟨F, hF, hsum⟩ := h (mob b z) (mob_mem hb hz) R hR
  have hρ : ∀ a ∈ F, rho (mob b a) z = rho a (mob b z) := fun a ha ↦
    rho_mob_left hb (hΛ (hF a ha).1) hz
  refine ⟨F.image (mob b), fun c hc ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨mem_image_of_mem _ (hF a ha).1, (hρ a ha).trans_lt (hF a ha).2⟩
  · rw [Finset.sum_image ((mob_injOn hb).mono fun a ha ↦ hΛ (hF a ha).1)]
    exact hsum.trans_eq (Finset.sum_congr rfl fun a ha ↦ by rw [hρ a ha])

/-! ## From the densities to the sums -/

/-- `log (1 / (1 - r))` is nondecreasing in `r < 1`. -/
private theorem log_one_div_one_sub_mono {r R : ℝ} (h : r ≤ R) (hR : R < 1) :
    Real.log (1 / (1 - r)) ≤ Real.log (1 / (1 - R)) := by
  have : 0 < 1 - R := by linarith
  have : 0 < 1 - r := by linarith
  exact Real.log_le_log (by positivity) (by gcongr)

/-- A finite sum over points of `S` is at most the sum over `S` in `[0, ∞]`. -/
private theorem ofReal_sum_le_tsum {S : Set ℂ} (f : ℂ → ℝ) (F : Finset ℂ) (hF : ∀ a ∈ F, a ∈ S) :
    ENNReal.ofReal (∑ a ∈ F, f a) ≤ ∑' a : S, ENNReal.ofReal (f a) := by
  classical
  have h1 : ENNReal.ofReal (∑ a ∈ F, f a) ≤ ∑ a ∈ F, ENNReal.ofReal (f a) :=
    Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
      (fun _ _ ↦ ENNReal.ofReal_add_le) _ _
  refine h1.trans ?_
  rw [← Finset.sum_subtype_of_mem (fun a ↦ ENNReal.ofReal (f a)) hF]
  exact sum_le_tsum (f := fun a : S ↦ ENNReal.ofReal (f a)) _

/-- An upper bound of the quotient in `D⁺` bounds the finite sums. -/
private theorem sum_le_of_quotient_lt {z : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hq : densityQuotient Λ z r < ENNReal.ofReal β) (F : Finset ℂ)
    (hF : ∀ a ∈ F, a ∈ Λ ∧ rho a z < r) :
    ∑ a ∈ F, (1 - rho a z) ≤ β * Real.log (1 / (1 - r)) := by
  have hℓ := log_one_div_one_sub_pos ⟨hr, hr1⟩
  have hβ : 0 < β := ENNReal.ofReal_pos.1 (pos_of_gt hq)
  rw [densityQuotient, ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hℓ).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hβ.le] at hq
  have := (ofReal_sum_le_tsum (S := {a | a ∈ Λ ∧ rho a z < r}) (fun a ↦ 1 - rho a z) F
    hF).trans hq.le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

/-- A lower bound of the quotient in `D⁻` gives a finite set with a large sum. -/
private theorem exists_sum_of_lt_quotient {z : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hα : 0 ≤ α)
    (hq : ENNReal.ofReal α < densityQuotient Λ z r) :
    ∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ rho a z < r) ∧
      α * Real.log (1 / (1 - r)) < ∑ a ∈ F, (1 - rho a z) := by
  have hℓ := log_one_div_one_sub_pos ⟨hr, hr1⟩
  rw [densityQuotient, ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.ofReal_pos.2 hℓ).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hα, tsum_eq_iSup_sum,
    lt_iSup_iff] at hq
  obtain ⟨G, hG⟩ := hq
  refine ⟨G.map (Function.Embedding.subtype _), fun a ha ↦ ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ha
    exact x.property
  · rw [Finset.sum_map]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ sub_nonneg.2 (x.property.2.trans hr1).le] at hG
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 hG

/-- A property that holds for `r → 1` holds in an interval `(R₀, 1)` with `R₀ ≥ 0`. -/
private theorem exists_Ioo_of_eventually {p : ℝ → Prop} (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), p r) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ R₀ < 1 ∧ ∀ r, R₀ < r → r < 1 → p r := by
  obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' zero_lt_one).1 h
  exact ⟨max l 0, le_max_right _ _, max_lt hl zero_lt_one,
    fun r hr hr1 ↦ hsub ⟨(le_max_left _ _).trans_lt hr, hr1⟩⟩

/-- Separation alone gives an upper sum, with a constant that depends only on `δ`. -/
theorem exists_upperSum_of_sepBy (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ C C := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_one_sub_norm_le hδ hδ1
  refine ⟨C, hC.le, fun Λ hΛ z hz R hR F hF ↦ ?_⟩
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hF a ha).1
  have hsep : SepBy δ (F.image (mob z) : Set ℂ) := by
    refine (hΛ.image_mob hz).mono ?_
    rw [Finset.coe_image]
    exact image_mono fun a ha ↦ (hF a ha).1
  have key := hsum _ hsep R hR fun c hc ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact (norm_mob' z a).trans_le (hF a ha).2.le
  rw [Finset.sum_image ((mob_injOn hz).mono hF𝔻)] at key
  simp only [norm_mob'] at key
  linarith

/-- If `D⁺(Λ) < β`, the sums over `ρ(a, z) < R` are at most `β log (1 / (1 - R)) + C`. -/
theorem exists_upperSum (h : upperDensity Λ < ENNReal.ofReal β) :
    ∃ C : ℝ, 0 ≤ C ∧ UpperSum Λ β C := by
  have hβ : 0 < β := ENNReal.ofReal_pos.1 (pos_of_gt h)
  obtain ⟨R₀, hR₀, hR₀1, hq⟩ := exists_Ioo_of_eventually (eventually_lt_of_limsup_lt h)
  set R₁ := (1 + R₀) / 2 with hR₁
  have h01 : R₀ < R₁ := by linarith
  have h11 : R₁ < 1 := by linarith
  have h10 : 0 < R₁ := by linarith
  have key : ∀ z ∈ 𝔻, ∀ r, R₀ < r → r < 1 → ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ rho a z < r) →
      ∑ a ∈ F, (1 - rho a z) ≤ β * Real.log (1 / (1 - r)) := fun z hz r hr hr1 ↦
    sum_le_of_quotient_lt (hR₀.trans_lt hr) hr1
      ((le_iSup₂ (f := fun z (_ : z ∈ 𝔻) ↦ densityQuotient Λ z r) z hz).trans_lt (hq r hr hr1))
  have hC : 0 ≤ β * Real.log (1 / (1 - R₁)) :=
    mul_nonneg hβ.le (log_one_div_one_sub_pos ⟨h10, h11⟩).le
  refine ⟨_, hC, fun z hz R hR F hF ↦ ?_⟩
  rcases lt_or_ge R₀ R with hlt | hle
  · exact (key z hz R hlt hR.2 F hF).trans (le_add_of_nonneg_right hC)
  · have := key z hz R₁ h01 h11 F fun a ha ↦ ⟨(hF a ha).1, (hF a ha).2.trans (hle.trans_lt h01)⟩
    exact this.trans (le_add_of_nonneg_left (mul_nonneg hβ.le (log_one_div_one_sub_nonneg hR)))

/-- If `D⁻(Λ) > α`, the sums over `ρ(a, z) < R` are at least `α log (1 / (1 - R)) - C`. -/
theorem exists_lowerSum (h : ENNReal.ofReal α < lowerDensity Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ LowerSum Λ α C := by
  rcases le_or_gt α 0 with hα | hα
  · refine ⟨0, le_rfl, fun z _ R hR ↦ ⟨∅, by simp, ?_⟩⟩
    simpa using mul_nonpos_of_nonpos_of_nonneg hα (log_one_div_one_sub_nonneg hR)
  obtain ⟨R₀, hR₀, hR₀1, hq⟩ := exists_Ioo_of_eventually (eventually_lt_of_lt_liminf h)
  set R₁ := (1 + R₀) / 2 with hR₁
  have h01 : R₀ < R₁ := by linarith
  have h11 : R₁ < 1 := by linarith
  have h10 : 0 < R₁ := by linarith
  have hC : 0 ≤ α * Real.log (1 / (1 - R₁)) :=
    mul_nonneg hα.le (log_one_div_one_sub_pos ⟨h10, h11⟩).le
  refine ⟨_, hC, fun z hz R hR ↦ ?_⟩
  rcases lt_or_ge R₀ R with hlt | hle
  · obtain ⟨F, hF, hsum⟩ := exists_sum_of_lt_quotient (hR₀.trans_lt hlt) hR.2 hα.le
      ((hq R hlt hR.2).trans_le
        (iInf₂_le (f := fun z (_ : z ∈ 𝔻) ↦ densityQuotient Λ z R) z hz))
    exact ⟨F, hF, (sub_le_self _ hC).trans hsum.le⟩
  · refine ⟨∅, by simp, ?_⟩
    have := mul_le_mul_of_nonneg_left (log_one_div_one_sub_mono (hle.trans h01.le) h11) hα.le
    simpa using this

/-- `D⁻(Λ) ≤ D⁺(Λ)` (p. 910). -/
theorem lowerDensity_le_upperDensity (Λ : Set ℂ) : lowerDensity Λ ≤ upperDensity Λ := by
  refine (liminf_le_liminf (Eventually.of_forall fun r ↦ ?_)).trans liminf_le_limsup
  have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  exact (iInf₂_le (f := fun z (_ : z ∈ 𝔻) ↦ densityQuotient Λ z r) 0 h0).trans
    (le_iSup₂ (f := fun z (_ : z ∈ 𝔻) ↦ densityQuotient Λ z r) 0 h0)

/-- `D⁺(Λ) < ∞` for separated `Λ` (p. 910). -/
theorem upperDensity_lt_top (hΛ : IsSeparatedSeq Λ) : upperDensity Λ < ∞ := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨C, hC, hsum⟩ := exists_upperSum_of_sepBy hδ hδ1
  refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) (ENNReal.ofReal_lt_top (r := 2 * C))
  have h1 : (0 : ℝ) < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  have h2 : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
  filter_upwards [Ioo_mem_nhdsLT h2] with r hr
  have hr0 : 0 < r := h1.trans hr.1
  have hℓ : 1 ≤ Real.log (1 / (1 - r)) :=
    (le_log_one_div_iff (by linarith [hr.2])).2 (by linarith [hr.1])
  refine iSup₂_le fun z hz ↦ ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (by positivity), tsum_eq_iSup_sum]
  refine iSup_le fun G ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ sub_nonneg.2 (x.property.2.trans hr.2).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hsum Λ hsep z hz r ⟨hr0.le, hr.2⟩ (G.map (Function.Embedding.subtype _)) fun a ha ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 ha
    exact x.property
  rw [Finset.sum_map] at this
  refine this.trans ?_
  nlinarith

/-- If finitely many disks of radius `ρ` cover the annulus `1 - 2h ≤ |w| ≤ 1 - h`, there are at
least `h / ρ²` of them. -/
private theorem card_of_annulus_cover {h ρ : ℝ} (hh : 0 < h) (hh3 : h ≤ 1 / 3) (hρ : 0 < ρ)
    (F : Finset ℂ) (c : ℂ → ℂ)
    (hcover : closedBall (0 : ℂ) (1 - h) \ ball 0 (1 - 2 * h) ⊆ ⋃ a ∈ F, closedBall (c a) ρ) :
    h / ρ ^ 2 ≤ F.card := by
  have hsub : ball (0 : ℂ) (1 - 2 * h) ⊆ closedBall 0 (1 - h) :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have h1 : volume.real (closedBall (0 : ℂ) (1 - h) \ ball 0 (1 - 2 * h)) ≤
      F.card * (Real.pi * ρ ^ 2) := by
    refine (measureReal_mono hcover ?_).trans ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
    · exact (measure_biUnion_lt_top F.finite_toSet fun a _ ↦ measure_closedBall_lt_top).ne
    · simp [Complex.volume_real_closedBall _ hρ.le]
  rw [measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
    Complex.volume_real_closedBall 0 (by linarith), Complex.volume_real_ball 0 (by linarith)] at h1
  rw [div_le_iff₀ (by positivity)]
  have h2 : Real.pi * h ≤ Real.pi * (F.card * ρ ^ 2) := by
    have : h ≤ (1 - h) ^ 2 - (1 - 2 * h) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this Real.pi_pos.le
    linarith
  exact le_of_mul_le_mul_left h2 Real.pi_pos

/-- Area count: if the disks `D(a, r₀)` cover `𝔻`, the points at distance comparable to `h` from
the circle contribute a fixed amount to `∑ (1 - |a|)`. -/
private theorem exists_sum_annulus_of_cover {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Λ : Set ℂ, IsSeparatedSeq Λ → (∀ w ∈ 𝔻, ∃ a ∈ Λ, w ∈ pdisk a r₀) →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 3 → ∃ F : Finset ℂ,
        (∀ a ∈ F, a ∈ Λ ∧ (1 - r₀) / (1 + r₀) * h ≤ 1 - ‖a‖ ∧
          1 - ‖a‖ ≤ 2 * h / ((1 - r₀) / (1 + r₀))) ∧ c₀ ≤ ∑ a ∈ F, (1 - ‖a‖) := by
  set κ := (1 - r₀) / (1 + r₀)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hr2 : 0 < 1 - r₀ ^ 2 := by nlinarith
  set K := 2 / (1 - r₀ ^ 2) with hK
  have hK0 : 0 < K := div_pos two_pos hr2
  refine ⟨κ ^ 3 / (4 * K ^ 2), by positivity, fun Λ hΛ hcov h hh hh3 ↦ ?_⟩
  have hfin : {a | a ∈ Λ ∧ κ * h ≤ 1 - ‖a‖ ∧ 1 - ‖a‖ ≤ 2 * h / κ}.Finite := by
    refine (hΛ.finite_inter_closedBall (s := 1 - κ * h) (by nlinarith)).subset fun a ha ↦ ?_
    exact ⟨ha.1, mem_closedBall_zero_iff.2 (by linarith [ha.2.1])⟩
  set F := hfin.toFinset
  have hmem : ∀ a ∈ F, a ∈ Λ ∧ κ * h ≤ 1 - ‖a‖ ∧ 1 - ‖a‖ ≤ 2 * h / κ := fun a ha ↦
    hfin.mem_toFinset.1 ha
  refine ⟨F, hmem, ?_⟩
  have hcover : closedBall (0 : ℂ) (1 - h) \ ball 0 (1 - 2 * h) ⊆
      ⋃ a ∈ F, closedBall ((((1 - r₀ ^ 2) / (1 - r₀ ^ 2 * ‖a‖ ^ 2) : ℝ) : ℂ) * a)
        (K * (2 * h / κ)) := by
    rintro w ⟨hw1, hw2⟩
    rw [mem_closedBall_zero_iff] at hw1
    rw [mem_ball_zero_iff, not_lt] at hw2
    have hw : w ∈ 𝔻 := mem_ball_zero_iff.2 (by linarith)
    obtain ⟨a, ha, hwa⟩ := hcov w hw
    have ha𝔻 := hΛ.subset ha
    have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.1 ha𝔻
    have h1 : (1 - ‖a‖) * κ ≤ 1 - ‖w‖ := one_sub_norm_mul_le ha𝔻 hw hwa.2
    have h2 : (1 - ‖w‖) * κ ≤ 1 - ‖a‖ := one_sub_norm_mul_le hw ha𝔻 (rho_comm a w ▸ hwa.2)
    have haF : a ∈ F := by
      refine hfin.mem_toFinset.2 ⟨ha, ?_, ?_⟩
      · nlinarith
      · rw [le_div_iff₀ hκ0]; linarith
    refine mem_iUnion₂.2 ⟨a, haF, ?_⟩
    rw [pdisk_eq_closedBall ha𝔻 hr₀ hr₀1] at hwa
    refine closedBall_subset_closedBall ?_ hwa
    have ha2 : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha1.le
    have hden : 1 - r₀ ^ 2 ≤ 1 - r₀ ^ 2 * ‖a‖ ^ 2 := by nlinarith [sq_nonneg r₀]
    have hnum : r₀ * (1 - ‖a‖ ^ 2) ≤ 2 * (1 - ‖a‖) := by
      have : 0 ≤ 1 - ‖a‖ ^ 2 := by linarith
      nlinarith [norm_nonneg a]
    calc r₀ * (1 - ‖a‖ ^ 2) / (1 - r₀ ^ 2 * ‖a‖ ^ 2) ≤ 2 * (1 - ‖a‖) / (1 - r₀ ^ 2) :=
          div_le_div₀ (by linarith) hnum hr2 hden
      _ = K * (1 - ‖a‖) := by rw [hK]; ring
      _ ≤ K * (2 * h / κ) := mul_le_mul_of_nonneg_left (hmem a haF).2.2 hK0.le
  have hcard := card_of_annulus_cover hh hh3 (by positivity) F _ hcover
  have hsum : F.card * (κ * h) ≤ ∑ a ∈ F, (1 - ‖a‖) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun a ha ↦ (hmem a ha).2.1
  refine le_trans ?_ hsum
  have e : κ ^ 3 / (4 * K ^ 2) = h / (K * (2 * h / κ)) ^ 2 * (κ * h) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

/-- A covering of `𝔻` by the disks `D(a, r₀)` gives a lower sum at the origin. -/
private theorem exists_sum_of_cover {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    ∃ α C : ℝ, 0 < α ∧ ∀ Λ : Set ℂ, IsSeparatedSeq Λ → (∀ w ∈ 𝔻, ∃ a ∈ Λ, w ∈ pdisk a r₀) →
      ∀ R ∈ Ico (0 : ℝ) 1, ∃ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ ‖a‖ < R) ∧
        α * Real.log (1 / (1 - R)) - C ≤ ∑ a ∈ F, (1 - ‖a‖) := by
  obtain ⟨c₀, hc₀, hann⟩ := exists_sum_annulus_of_cover hr₀ hr₀1
  set κ := (1 - r₀) / (1 + r₀)
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκ1 : κ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  set q := κ ^ 2 / 4 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by nlinarith
  set L := -Real.log q with hL
  have hL0 : 0 < L := neg_pos.2 (Real.log_neg hq0 hq1)
  refine ⟨c₀ / L, c₀ - c₀ / L * Real.log (κ / 3), div_pos hc₀ hL0, fun Λ hΛ hcov R hR ↦ ?_⟩
  have hh : ∀ k : ℕ, 0 < q ^ k / 3 ∧ q ^ k / 3 ≤ 1 / 3 := fun k ↦
    ⟨by positivity, by have := pow_le_one₀ (n := k) hq0.le hq1.le; linarith⟩
  choose S hS hSsum using fun k : ℕ ↦ hann Λ hΛ hcov _ (hh k).1 (hh k).2
  set x := (Real.log (1 / (1 - R)) + Real.log (κ / 3)) / L with hx
  set N := ⌊x⌋₊ with hN
  have hdisj : ∀ i j : ℕ, i < j → Disjoint (S i) (S j) := by
    intro i j hij
    refine Finset.disjoint_left.2 fun a hai haj ↦ ?_
    have h1 := (hS i a hai).2.1
    have h2 := (hS j a haj).2.2
    have h3 : q ^ j ≤ q ^ i * q := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hq0.le hq1.le hij
    have h4 : 2 * (q ^ j / 3) / κ ≤ κ * (q ^ i / 3) / 2 := by
      rw [div_le_iff₀ hκ0]
      have e : κ * (q ^ i / 3) / 2 * κ = 2 * (q ^ i * q / 3) := by rw [hq]; ring
      rw [e]
      linarith
    have h5 : 0 < κ * (q ^ i / 3) := mul_pos hκ0 (hh i).1
    linarith
  refine ⟨(Finset.range N).biUnion S, fun a ha ↦ ?_, ?_⟩
  · obtain ⟨k, hk, hak⟩ := Finset.mem_biUnion.1 ha
    refine ⟨(hS k a hak).1, ?_⟩
    have h1 := (hS k a hak).2.1
    have hkx : (k : ℝ) + 1 ≤ x := by
      have hkN : k + 1 ≤ N := Finset.mem_range.1 hk
      have hx0 : 0 ≤ x := by
        by_contra! hx0
        rw [hN, Nat.floor_of_nonpos hx0.le] at hkN
        omega
      exact_mod_cast (Nat.le_floor_iff hx0).1 hkN
    have h2 : 1 - R < κ * (q ^ k / 3) := by
      have hR1 : 0 < 1 - R := by linarith [hR.2]
      rw [← Real.log_lt_log_iff hR1 (mul_pos hκ0 (hh k).1)]
      have e : Real.log (κ * (q ^ k / 3)) = Real.log (κ / 3) - k * L := by
        rw [show κ * (q ^ k / 3) = κ / 3 * q ^ k by ring,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
        ring
      rw [hx, le_div_iff₀ hL0, one_div, Real.log_inv] at hkx
      rw [e]
      linarith
    linarith
  · rw [Finset.sum_biUnion fun i _ j _ hij ↦ ?_]
    swap
    · rcases hij.lt_or_gt with h | h
      exacts [hdisj i j h, (hdisj j i h).symm]
    have h1 : N * c₀ ≤ ∑ k ∈ Finset.range N, ∑ a ∈ S k, (1 - ‖a‖) := by
      have := Finset.card_nsmul_le_sum (Finset.range N) _ c₀ fun k _ ↦ hSsum k
      rwa [Finset.card_range, nsmul_eq_mul] at this
    refine le_trans ?_ h1
    have h2 : x - 1 ≤ N := by linarith [Nat.lt_floor_add_one x]
    have h3 := mul_le_mul_of_nonneg_right h2 hc₀.le
    have e : (x - 1) * c₀ =
        c₀ / L * Real.log (1 / (1 - R)) - (c₀ - c₀ / L * Real.log (κ / 3)) := by
      rw [hx]; ring
    linarith

/-- The disks `D(a, r₀)` of a uniformly dense sequence, moved by a Möbius map, still cover `𝔻`. -/
private theorem exists_lowerSum_of_isUniformlyDense (h : IsUniformlyDense Λ) :
    ∃ α C : ℝ, 0 < α ∧ LowerSum Λ α C := by
  obtain ⟨r₁, hr₁, hcov⟩ := h.covering
  obtain ⟨δ, hδ, -, hsep⟩ := h.toIsSeparatedSeq.exists_sepBy
  set r₀ := max r₁ 0
  have hr₀1 : r₀ < 1 := max_lt hr₁ one_pos
  obtain ⟨α, C, hα, hsum⟩ := exists_sum_of_cover (le_max_right r₁ 0) hr₀1
  refine ⟨α, C, hα, fun z hz R hR ↦ ?_⟩
  have hsep' := (hsep.image_mob hz).isSeparatedSeq hδ
  have hcov' : ∀ w ∈ 𝔻, ∃ a ∈ mob z '' Λ, w ∈ pdisk a r₀ := by
    intro w hw
    have hw' : mob z w ∈ ⋃ a ∈ Λ, pdisk a r₁ := hcov ▸ mob_mem hz hw
    obtain ⟨a, ha, haw⟩ := mem_iUnion₂.1 hw'
    refine ⟨mob z a, mem_image_of_mem _ ha, hw, ?_⟩
    exact (rho_mob_left hz (hsep.subset ha) hw).trans_le (haw.2.trans (le_max_left _ _))
  obtain ⟨F, hF, hFsum⟩ := hsum _ hsep' hcov' R hR
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hsep'.subset (hF a ha).1
  have hback : ∀ a ∈ F, rho (mob z a) z = ‖a‖ := fun a ha ↦ rho_mob_self hz (hF𝔻 a ha)
  refine ⟨F.image (mob z), fun c hc ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨b, hb, hba⟩ := (hF a ha).1
    refine ⟨?_, (hback a ha).trans_lt (hF a ha).2⟩
    rwa [← hba, mob_mob hz (ball_subset_closedBall (hsep.subset hb))]
  · rw [Finset.sum_image ((mob_injOn hz).mono hF𝔻)]
    exact hFsum.trans_eq (Finset.sum_congr rfl fun a ha ↦ by rw [hback a ha])

/-- `D⁻(Λ) > 0` if and only if the separated sequence `Λ` is uniformly dense (p. 910). -/
theorem lowerDensity_pos_iff (hΛ : IsSeparatedSeq Λ) :
    0 < lowerDensity Λ ↔ IsUniformlyDense Λ := by
  constructor
  · intro hpos
    by_contra hnd
    refine hpos.ne' (le_antisymm (liminf_le_of_frequently_le' (Eventually.frequently ?_)) zero_le)
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < 1)
    have hz : ∃ z ∈ 𝔻, z ∉ ⋃ a ∈ Λ, pdisk a r := by
      by_contra! hcov
      exact hnd ⟨hΛ, r, hr, Subset.antisymm hcov (iUnion₂_subset fun a _ w hw ↦ hw.1)⟩
    obtain ⟨z, hz, hznot⟩ := hz
    have hempty : IsEmpty {a | a ∈ Λ ∧ rho a z < r} :=
      ⟨fun ⟨a, ha, haz⟩ ↦ hznot (mem_iUnion₂.2 ⟨a, ha, hz, haz.le⟩)⟩
    refine (iInf₂_le (f := fun z (_ : z ∈ 𝔻) ↦ densityQuotient Λ z r) z hz).trans_eq ?_
    rw [densityQuotient, tsum_empty, ENNReal.zero_div]
  · intro hud
    obtain ⟨α, C, hα, hlow⟩ := exists_lowerSum_of_isUniformlyDense hud
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 (half_pos hα)) (le_liminf_of_le (h := ?_))
    set M := 2 * |C| / α + 1 with hM
    have hM0 : 0 < M := by positivity
    have h1 : 1 - Real.exp (-M) < 1 := by linarith [Real.exp_pos (-M)]
    have h0 : 0 < 1 - Real.exp (-M) := by
      have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM0)
      linarith
    filter_upwards [Ioo_mem_nhdsLT h1] with r hr
    have hr0 : 0 < r := h0.trans hr.1
    have hℓ := log_one_div_one_sub_pos ⟨hr0, hr.2⟩
    have hMℓ : M ≤ Real.log (1 / (1 - r)) :=
      (le_log_one_div_iff (by linarith [hr.2])).2 (by linarith [hr.1])
    refine le_iInf₂ fun z hz ↦ ?_
    obtain ⟨F, hF, hsum⟩ := hlow z hz r ⟨hr0.le, hr.2⟩
    rw [densityQuotient, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hℓ).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul (half_pos hα).le]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (ofReal_sum_le_tsum (S := {a | a ∈ Λ ∧ rho a z < r}) (fun a ↦ 1 - rho a z) F hF)
    have h2 : α * M = 2 * |C| + α := by rw [hM]; field_simp
    have h3 := mul_le_mul_of_nonneg_left hMℓ hα.le
    linarith [le_abs_self C]

/-! ## Sums of Green functions over annuli -/

/-- Upper estimate: for all `z ∈ 𝔻` the points `|a| ≤ s` with `ρ(a, z) ≥ δ₀` satisfy
`∑ G_a(z) ≤ β log⁺ ((1 - |z|) / (1 - s)) + C`. -/
theorem exists_sum_green_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ 𝔻,
      ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * max 0 (Real.log ((1 - ‖z‖) / (1 - s))) + C := by
  obtain ⟨Ct, hCt, htail⟩ := exists_sum_tail_le hδ hδ1
  obtain ⟨Cs, hCs, hsq⟩ := exists_sum_sq_le hδ hδ1
  refine ⟨C₀ + Cs / δ₀ + Ct / δ₀, by positivity, fun Λ hΛ hU s hs z hz F hF ↦ ?_⟩
  have ht : 0 < 1 - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have hh : 0 < 1 - s := sub_pos.2 hs.2
  set m := min 1 ((1 - s) / (1 - ‖z‖)) with hm
  have hm0 : 0 < m := lt_min one_pos (div_pos hh ht)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hR : 1 - m ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlog : Real.log (1 / (1 - (1 - m))) =
      max 0 (Real.log ((1 - ‖z‖) / (1 - s))) := by
    rw [sub_sub_cancel, one_div, Real.log_inv]
    have e : Real.log ((1 - ‖z‖) / (1 - s)) = -Real.log ((1 - s) / (1 - ‖z‖)) := by
      rw [← Real.log_inv, inv_div]
    rw [e]
    rcases le_total 1 ((1 - s) / (1 - ‖z‖)) with h | h
    · rw [hm, min_eq_left h, Real.log_one, neg_zero, max_eq_left]
      exact neg_nonpos.2 (Real.log_nonneg h)
    · rw [hm, min_eq_right h, max_eq_right]
      exact neg_nonneg.2 (Real.log_nonpos (div_pos hh ht).le h)
  have hsep : ∀ G ⊆ F, SepBy δ (G : Set ℂ) := fun G hG ↦
    hΛ.mono fun a ha ↦ (hF a (hG ha)).1
  have h𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hF a ha).1
  set F₁ := F.filter fun a ↦ rho a z < 1 - m with hF₁
  set F₂ := F.filter fun a ↦ ¬ rho a z < 1 - m with hF₂
  have hmem₁ : ∀ a ∈ F₁, a ∈ F ∧ rho a z < 1 - m := fun a ha ↦ Finset.mem_filter.1 ha
  have hmem₂ : ∀ a ∈ F₂, a ∈ F ∧ 1 - m ≤ rho a z := fun a ha ↦
    ⟨(Finset.mem_filter.1 ha).1, not_lt.1 (Finset.mem_filter.1 ha).2⟩
  have hsum₂ : ∑ a ∈ F₂, green a z ≤ Ct / δ₀ := by
    have h1 := htail F₂ (hsep _ (Finset.filter_subset _ _)) s hs
      (fun a ha ↦ (hF a (hmem₂ a ha).1).2.1) z hz (1 - m) ⟨hR.1, hR.2.le⟩
      (by rw [sub_sub_cancel]; exact min_le_right _ _) fun a ha ↦ (hmem₂ a ha).2
    refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
      ((Finset.sum_div _ _ _).symm.trans_le (div_le_div_of_nonneg_right h1 hδ₀.le))
    have haF := (hmem₂ a ha).1
    exact green_le_of_le_rho (h𝔻 a haF) hz hδ₀ (hF a haF).2.2
  have hsum₁ : ∑ a ∈ F₁, green a z ≤
      β * max 0 (Real.log ((1 - ‖z‖) / (1 - s))) + C₀ + Cs / δ₀ := by
    have h1 := hU z hz (1 - m) hR F₁ fun a ha ↦
      ⟨(hF a (hmem₁ a ha).1).1, (hmem₁ a ha).2⟩
    rw [hlog] at h1
    have h2 := hsq F₁ (hsep _ (Finset.filter_subset _ _)) z hz
    have h3 : ∑ a ∈ F₁, green a z ≤
        ∑ a ∈ F₁, ((1 - rho a z) + (1 - rho a z ^ 2) ^ 2 / δ₀) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have haF := (hmem₁ a ha).1
      refine (green_le (h𝔻 a haF) hz).trans (add_le_add le_rfl ?_)
      have h0 := rho_nonneg a z
      have h1' := (rho_lt_one (h𝔻 a haF) hz).le
      refine div_le_div₀ (sq_nonneg _) ?_ hδ₀ (hF a haF).2.2
      exact pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at h3
    have := div_le_div_of_nonneg_right h2 hδ₀.le
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F fun a ↦ rho a z < 1 - m, ← hF₁, ← hF₂]
  linarith

/-- The maximum principle on a disk for a function harmonic on the closed disk. -/
private theorem le_of_harmonic_of_le_sphere {W : ℂ → ℝ} {σ M : ℝ}
    (hW : HarmonicOnNhd W (closedBall 0 σ)) (hle : ∀ x ∈ sphere (0 : ℂ) σ, W x ≤ M) :
    ∀ x ∈ closedBall (0 : ℂ) σ, W x ≤ M :=
  TauCeti.SubharmonicOn.le_of_le_sphere (h := fun _ ↦ M)
    (HarmonicOnNhd.subharmonicOn (hW.mono ball_subset_closedBall))
    (fun x hx ↦ (hW x hx).1.continuousAt.continuousWithinAt)
    (harmonicOnNhd_const M) continuousOn_const hle

/-- Upper estimate for an annulus: `∑_{s' < |a| ≤ s} G_a(z) ≤ β log ((1 - s') / (1 - s)) + C` for
all `z ∈ 𝔻`, if the points with `ρ(a, z) < δ₀` are left out. -/
theorem exists_sum_green_annulus_le {δ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ₀ : 0 < δ₀)
    (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → UpperSum Λ β C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s ∧ δ₀ ≤ rho a z) →
      ∑ a ∈ F, green a z ≤ β * Real.log ((1 - s') / (1 - s)) + C := by
  set δ₁ := min δ₀ (1 / 3)
  have hδ₁0 : 0 < δ₁ := lt_min hδ₀ (by norm_num)
  obtain ⟨C, hC, hsum⟩ := exists_sum_green_le (β := β) hδ hδ1 hδ₁0 hC₀
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨β * Real.log 2 + C, by positivity,
    fun Λ hΛ hU s' s hs' hs's hs z hz F hF ↦ ?_⟩
  have hh : 0 < 1 - s := sub_pos.2 hs
  have hh' : 0 < 1 - s' := by linarith
  have hL : 0 ≤ Real.log ((1 - s') / (1 - s)) :=
    Real.log_nonneg ((one_le_div hh).2 (by linarith))
  -- the estimate at the points that are not too close to the origin
  have near : ∀ w ∈ 𝔻, 1 - ‖w‖ ≤ 2 * (1 - s') → (∀ a ∈ F, δ₁ ≤ rho a w) →
      ∑ a ∈ F, green a w ≤ β * Real.log ((1 - s') / (1 - s)) + (β * Real.log 2 + C) := by
    intro w hw hwn hρ
    have h1 := hsum Λ hΛ hU s ⟨hs'.trans hs's, hs⟩ w hw F fun a ha ↦
      ⟨(hF a ha).1, (hF a ha).2.2.1, hρ a ha⟩
    have ht : 0 < 1 - ‖w‖ := sub_pos.2 (mem_ball_zero_iff.1 hw)
    have h2 : max 0 (Real.log ((1 - ‖w‖) / (1 - s))) ≤
        Real.log 2 + Real.log ((1 - s') / (1 - s)) := by
      refine max_le (add_nonneg hlog2 hL) ?_
      rw [← Real.log_mul two_ne_zero (div_pos hh' hh).ne', ← mul_div_assoc]
      exact Real.log_le_log (div_pos ht hh) (div_le_div_of_nonneg_right hwn hh.le)
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    linarith
  rcases le_or_gt (1 - ‖z‖) (2 * (1 - s')) with hz' | hz'
  · exact near z hz hz' fun a ha ↦ (min_le_left _ _).trans (hF a ha).2.2.2
  set σ := 2 * s' - 1
  have : σ = 2 * s' - 1 := rfl
  have hzσ : ‖z‖ < σ := by linarith
  have hσ1 : σ < 1 := by linarith
  have : σ ≤ s' := by linarith
  have hsub : closedBall (0 : ℂ) σ ⊆ 𝔻 := closedBall_subset_ball hσ1
  refine le_of_harmonic_of_le_sphere (W := fun w ↦ ∑ a ∈ F, green a w)
    (harmonicOnNhd_sum_green (fun a ha ↦ hΛ.subset (hF a ha).1) hsub fun a ha haσ ↦ ?_)
    (fun w hw ↦ ?_) z (mem_closedBall_zero_iff.2 hzσ.le)
  · rw [mem_closedBall_zero_iff] at haσ
    linarith [(hF a ha).2.1]
  · have hwσ : ‖w‖ = σ := mem_sphere_zero_iff_norm.1 hw
    have hw𝔻 : w ∈ 𝔻 := hsub (sphere_subset_closedBall hw)
    refine near w hw𝔻 (by linarith) fun a ha ↦ (min_le_right _ _).trans ?_
    exact one_third_le_rho (hΛ.subset (hF a ha).1) hw𝔻 (by linarith [(hF a ha).2.1])

/-- Lower estimate for an annulus: `∑_{s' < |a| ≤ s} G_a(z) ≥ α log ((1 - s') / (1 - s)) - C` for
`|z| ≤ s'`. -/
theorem exists_le_sum_green_annulus (hδ : 0 < δ) (hδ1 : δ < 1) (hα : 0 ≤ α) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Λ : Set ℂ, SepBy δ Λ → LowerSum Λ α C₀ → ∀ s' s : ℝ, 0 ≤ s' → s' ≤ s →
      s < 1 → ∀ F : Finset ℂ, (∀ a, a ∈ F ↔ a ∈ Λ ∧ s' < ‖a‖ ∧ ‖a‖ ≤ s) → ∀ z : ℂ, ‖z‖ ≤ s' →
      α * Real.log ((1 - s') / (1 - s)) - C ≤ ∑ a ∈ F, green a z := by
  obtain ⟨Ct, hCt, htail⟩ := exists_sum_tail_le hδ hδ1
  have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨α * Real.log 2 + C₀ + Ct, by positivity,
    fun Λ hΛ hLow s' s hs' hs's hs F hF z hz ↦ ?_⟩
  have hh : 0 < 1 - s := sub_pos.2 hs
  have hh' : 0 < 1 - s' := by linarith
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hΛ.subset ((hF a).1 ha).1
  have hsub : closedBall (0 : ℂ) s' ⊆ 𝔻 := closedBall_subset_ball (hs's.trans_lt hs)
  have circle : ∀ ζ : ℂ, ‖ζ‖ = s' →
      α * Real.log ((1 - s') / (1 - s)) - (α * Real.log 2 + C₀ + Ct) ≤
        ∑ a ∈ F, green a ζ := by
    intro ζ hζ
    have hζ𝔻 : ζ ∈ 𝔻 := hsub (mem_closedBall_zero_iff.2 hζ.le)
    set m := min 1 (2 * (1 - s) / (1 - s')) with hm
    have hm0 : 0 < m := lt_min one_pos (by positivity)
    have hm1 : m ≤ 1 := min_le_left _ _
    obtain ⟨F₀, hF₀, hsum⟩ := hLow ζ hζ𝔻 (1 - m) ⟨by linarith, by linarith⟩
    have hle : ∀ a ∈ F₀, ‖a‖ ≤ s := by
      intro a ha
      have ha𝔻 := hΛ.subset (hF₀ a ha).1
      have hρ : rho ζ a < 1 - m := rho_comm a ζ ▸ (hF₀ a ha).2
      have hm' : m = 2 * (1 - s) / (1 - s') :=
        (min_choice _ _).resolve_left fun h ↦ by
          rw [← hm] at h
          linarith [rho_nonneg ζ a]
      have h1 := one_sub_norm_mul_half_le hζ𝔻 ha𝔻 hρ.le (by linarith)
      rw [hζ, sub_sub_cancel] at h1
      have e : (1 - s') * (m / 2) = 1 - s := by
        rw [hm']
        field_simp
      linarith
    have hlog : Real.log ((1 - s') / (1 - s)) - Real.log 2 ≤
        Real.log (1 / (1 - (1 - m))) := by
      rw [sub_sub_cancel, ← Real.log_div (div_pos hh' hh).ne' two_ne_zero]
      refine Real.log_le_log (div_pos (div_pos hh' hh) two_pos) ?_
      have e : (1 - s') / (1 - s) / 2 = 1 / (2 * (1 - s) / (1 - s')) := by
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le hm0 (min_le_right _ _)
    rw [← Finset.sum_filter_add_sum_filter_not F₀ fun a ↦ ‖a‖ ≤ s'] at hsum
    have hin : ∑ a ∈ F₀.filter (fun a ↦ ‖a‖ ≤ s'), (1 - rho a ζ) ≤ Ct := by
      have h1 := htail (F₀.filter fun a ↦ ‖a‖ ≤ s')
        (hΛ.mono fun a ha ↦ (hF₀ a (Finset.mem_filter.1 ha).1).1) s' ⟨hs', by linarith⟩
        (fun a ha ↦ (Finset.mem_filter.1 ha).2) ζ hζ𝔻 0 ⟨le_rfl, zero_le_one⟩
        (by rw [hζ, div_self hh'.ne', sub_zero]) fun a _ ↦ rho_nonneg _ _
      refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_) h1
      have ha𝔻 := hΛ.subset (hF₀ a (Finset.mem_filter.1 ha).1).1
      have h0 := rho_nonneg a ζ
      have h1' := (rho_lt_one ha𝔻 hζ𝔻).le
      nlinarith
    have hout : ∑ a ∈ F₀.filter (fun a ↦ ¬ ‖a‖ ≤ s'), (1 - rho a ζ) ≤ ∑ a ∈ F, green a ζ := by
      have hsubF : F₀.filter (fun a ↦ ¬ ‖a‖ ≤ s') ⊆ F := fun a ha ↦ by
        obtain ⟨ha0, ha'⟩ := Finset.mem_filter.1 ha
        exact (hF a).2 ⟨(hF₀ a ha0).1, not_le.1 ha', hle a ha0⟩
      refine le_trans (Finset.sum_le_sum fun a ha ↦ ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsubF fun a ha _ ↦
          green_nonneg (hF𝔻 a ha) (ball_subset_closedBall hζ𝔻))
      refine one_sub_rho_le_green (hF𝔻 a (hsubF ha)) hζ𝔻 fun h ↦ ?_
      exact (Finset.mem_filter.1 ha).2 (h ▸ hζ.le)
    have h4 := mul_le_mul_of_nonneg_left hlog hα
    linarith
  have hW : HarmonicOnNhd (fun w ↦ ∑ a ∈ F, green a w) (closedBall 0 s') :=
    harmonicOnNhd_sum_green hF𝔻 hsub fun a ha has ↦
      ((hF a).1 ha).2.1.not_ge (mem_closedBall_zero_iff.1 has)
  have key := le_of_harmonic_of_le_sphere hW.neg
    (M := -(α * Real.log ((1 - s') / (1 - s)) - (α * Real.log 2 + C₀ + Ct)))
    (fun ζ hζ ↦ neg_le_neg (circle ζ (mem_sphere_zero_iff_norm.1 hζ))) z
    (mem_closedBall_zero_iff.2 hz)
  exact neg_le_neg_iff.1 key

/-! ## Good centres -/

/-- If `D⁻(Λ) < α`, there are `r → 1` and centres `z` with
`∑_{1/2 < ρ(a, z) < r} G_a(z) ≤ α log (1 / (1 - r)) + C`. -/
theorem exists_center_le (hΛ : IsSeparatedSeq Λ)
    (h : lowerDensity Λ < ENNReal.ofReal α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ z ∈ 𝔻, ∀ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a z ∧ rho a z < r) →
      ∑ a ∈ F, green a z ≤ α * Real.log (1 / (1 - r)) + C := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  obtain ⟨Cs, hCs, hsq⟩ := exists_sum_sq_le hδ hδ1
  refine ⟨2 * Cs, by positivity, ?_⟩
  have h2 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ((frequently_lt_of_liminf_lt (h := h)).and_eventually (Ioo_mem_nhdsLT h2)).mono ?_
  rintro r ⟨hq, hr⟩
  obtain ⟨z, hq⟩ := iInf_lt_iff.1 hq
  obtain ⟨hz, hq⟩ := iInf_lt_iff.1 hq
  refine ⟨z, hz, fun F hF ↦ ?_⟩
  have h1 := sum_le_of_quotient_lt (by linarith [hr.1]) hr.2 hq F fun a ha ↦
    ⟨(hF a ha).1, (hF a ha).2.2⟩
  have h3 := hsq F (hsep.mono fun a ha ↦ (hF a ha).1) z hz
  have h4 : ∑ a ∈ F, green a z ≤ ∑ a ∈ F, ((1 - rho a z) + 2 * (1 - rho a z ^ 2) ^ 2) := by
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have ha𝔻 := hΛ.subset (hF a ha).1
    refine (green_le ha𝔻 hz).trans (add_le_add le_rfl ?_)
    have h0 := rho_nonneg a z
    have h1' := (rho_lt_one ha𝔻 hz).le
    have h5 : (1 - rho a z) ^ 2 ≤ (1 - rho a z ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    rw [div_le_iff₀ (by linarith [(hF a ha).2.1])]
    nlinarith [(hF a ha).2.1, sq_nonneg (1 - rho a z ^ 2)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  linarith

/-- First step of `exists_le_center`: a point near one of the zeros where the sum of the other
Green functions is large. -/
private theorem exists_near_point {δ δ₁ : ℝ} {L : Finset ℂ} (hL : SepBy δ (L : Set ℂ))
    (hδ₁ : 0 < δ₁) (hδ₁δ : δ₁ < δ) (hδ₁1 : δ₁ < 1) (hT : 0 < ∑ a ∈ L, (1 - ‖a‖)) :
    ∃ c ∈ L, ∃ x ∈ 𝔻, rho c x ≤ δ₁ ∧
      ∑ a ∈ L, (1 - ‖a‖) - 1 - Real.log (1 / δ₁) ≤ ∑ a ∈ L.erase c, green a x := by
  have h𝔻 : ∀ a ∈ L, a ∈ 𝔻 := fun a ha ↦ hL.subset ha
  have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hlog : 0 ≤ Real.log (1 / δ₁) :=
    Real.log_nonneg ((one_le_div hδ₁).2 hδ₁1.le)
  have hg0 : ∀ a ∈ L, a ≠ 0 → 1 - ‖a‖ ≤ green a 0 := fun a ha ha0 ↦ by
    simpa using one_sub_rho_le_green (h𝔻 a ha) h0 ha0
  by_cases hnear : ∃ c ∈ L, rho c 0 ≤ δ₁
  · obtain ⟨c, hc, hc0⟩ := hnear
    refine ⟨c, hc, 0, h0, hc0, ?_⟩
    have h1 : ∑ a ∈ L.erase c, (1 - ‖a‖) ≤ ∑ a ∈ L.erase c, green a 0 := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨hac, ha⟩ := Finset.mem_erase.1 ha
      refine hg0 a ha fun ha0 ↦ ?_
      have := hL.separated c hc a ha hac.symm
      rw [ha0] at this
      linarith
    rw [← Finset.add_sum_erase L _ hc] at hT ⊢
    linarith [norm_nonneg c]
  push Not at hnear
  set U : Set ℂ := 𝔻 \ ⋃ c ∈ L, pdisk c δ₁
  set V : ℂ → ℝ := fun w ↦ ∑ a ∈ L, green a w
  have hUo : IsOpen U :=
    isOpen_ball.sdiff (L.finite_toSet.isClosed_biUnion fun c hc ↦ isClosed_pdisk (h𝔻 c hc) hδ₁1)
  have hUsub : U ⊆ 𝔻 := sdiff_subset
  have hcl : closure U ⊆ closedBall 0 1 :=
    (closure_mono hUsub).trans closure_ball_subset_closedBall
  have hout : ∀ c ∈ L, ∀ x ∈ 𝔻, rho c x < δ₁ → x ∉ closure U := by
    intro c hc x hx hcx hxU
    have h1 : ContinuousAt (rho c) x :=
      (continuousOn_rho (h𝔻 c hc)).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)
    have h2 : ∀ᶠ y in 𝓝 x, y ∉ U := by
      filter_upwards [h1.eventually_lt_const hcx, isOpen_ball.mem_nhds hx] with y hy hy𝔻 hyU
      exact hyU.2 (mem_iUnion₂.2 ⟨c, hc, hy𝔻, hy.le⟩)
    exact (mem_closure_iff_frequently.1 hxU) h2
  have hpole : ∀ a ∈ L, a ∉ closure U := fun a ha ↦
    hout a ha a (h𝔻 a ha) (by rwa [rho_self])
  have hVc : ContinuousOn V (closure U) := continuousOn_sum_green h𝔻 hcl hpole
  have h0U : (0 : ℂ) ∈ U := by
    refine ⟨h0, fun h ↦ ?_⟩
    obtain ⟨c, hc, hc0⟩ := mem_iUnion₂.1 h
    exact (hnear c hc).not_ge hc0.2
  have hfr : (frontier U).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨0, h0U⟩, fun h ↦ by
      have h2 : (2 : ℂ) ∈ 𝔻 := hUsub (h ▸ mem_univ _)
      rw [mem_ball_zero_iff] at h2
      norm_num at h2⟩
  have hUb : Bornology.IsBounded U := isBounded_ball.subset hUsub
  obtain ⟨x, hx, hmax⟩ := (hUb.isCompact_closure.of_isClosed_subset isClosed_frontier
    frontier_subset_closure).exists_isMaxOn hfr (hVc.mono frontier_subset_closure)
  have hV0 : V 0 ≤ V x := by
    have hVh : HarmonicOnNhd V U :=
      harmonicOnNhd_sum_green h𝔻 hUsub fun a ha haU ↦ hpole a ha (subset_closure haU)
    exact hVh.subharmonicOn.le_of_le_frontier hUo hUb hVc (harmonicOnNhd_const (V x))
      continuousOn_const (fun y hy ↦ hmax hy) 0 (subset_closure h0U)
  have hTV : ∑ a ∈ L, (1 - ‖a‖) ≤ V 0 := Finset.sum_le_sum fun a ha ↦ by
    refine hg0 a ha fun ha0 ↦ ?_
    have := hnear a ha
    rw [ha0, rho_self] at this
    linarith
  rw [hUo.frontier_eq] at hx
  have hx1 : x ∈ 𝔻 := by
    refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hcl hx.1)).lt_of_ne fun h ↦ ?_)
    have : V x = 0 := Finset.sum_eq_zero fun a ha ↦
      green_eq_zero_of_mem_sphere (h𝔻 a ha) (mem_sphere_zero_iff_norm.2 h)
    linarith
  obtain ⟨c, hc, hcx⟩ := mem_iUnion₂.1 (not_not.1 fun h ↦ hx.2 ⟨hx1, h⟩)
  have hρ : rho c x = δ₁ := le_antisymm hcx.2 (not_lt.1 fun h ↦ hout c hc x hx1 h hx.1)
  refine ⟨c, hc, x, hx1, hρ.le, ?_⟩
  have h1 : V x = green c x + ∑ a ∈ L.erase c, green a x := (Finset.add_sum_erase L _ hc).symm
  have h2 : green c x = Real.log (1 / δ₁) := by rw [green, hρ, one_div, Real.log_inv]
  linarith

/-- Second step of `exists_le_center`: Harnack's inequality moves the estimate to the zero. -/
private theorem exists_center_sum {δ θ : ℝ} {L : Finset ℂ} (hL : SepBy δ (L : Set ℂ))
    (hδ : 0 < δ) (hδ1 : δ < 1) (hθ : 0 < θ) (hθ1 : θ < 1) (hT : 0 < ∑ a ∈ L, (1 - ‖a‖)) :
    ∃ c ∈ L, θ * (∑ a ∈ L, (1 - ‖a‖) - 1 - Real.log (1 / (δ * (1 - θ) / 4))) ≤
      ∑ a ∈ L.erase c, green a c := by
  set δ₁ := δ * (1 - θ) / 4 with hδ₁
  have hδ₁0 : 0 < δ₁ := div_pos (mul_pos hδ (sub_pos.2 hθ1)) four_pos
  have hδ₁δ : δ₁ < δ / 2 := by
    have := mul_pos hδ hθ
    rw [hδ₁]; linarith
  obtain ⟨c, hc, x, hx, hcx, hsum⟩ :=
    exists_near_point hL hδ₁0 (by linarith) (by linarith) hT
  refine ⟨c, hc, ?_⟩
  have h𝔻 : ∀ a ∈ L, a ∈ 𝔻 := fun a ha ↦ hL.subset ha
  have hc𝔻 := h𝔻 c hc
  set G := (L.erase c).image (mob c) with hG
  have hsumG : ∀ w ∈ 𝔻, ∑ b ∈ G, green b (mob c w) = ∑ a ∈ L.erase c, green a w := by
    intro w hw
    rw [hG, Finset.sum_image ((mob_injOn hc𝔻).mono fun a ha ↦ h𝔻 a (Finset.mem_of_mem_erase ha))]
    exact Finset.sum_congr rfl fun a ha ↦
      green_mob_mob hc𝔻 (h𝔻 a (Finset.mem_of_mem_erase ha)) hw
  have hG𝔻 : ∀ b ∈ G, b ∈ 𝔻 := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact mob_mem hc𝔻 (h𝔻 a (Finset.mem_of_mem_erase ha))
  have hsub : ball (0 : ℂ) (δ / 2) ⊆ 𝔻 := ball_subset_ball (by linarith)
  have hharm : HarmonicOnNhd (fun w ↦ ∑ b ∈ G, green b w) (ball 0 (δ / 2)) := by
    refine harmonicOnNhd_sum_green hG𝔻 hsub fun b hb hbball ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨hac, ha⟩ := Finset.mem_erase.1 ha
    rw [mem_ball_zero_iff, norm_mob] at hbball
    have := hL.separated c hc a ha hac.symm
    linarith
  have hwn : ‖mob c x‖ ≤ δ₁ := by rwa [norm_mob]
  have harnack := (hharm.harnack_inequality_center
    (fun w hw ↦ Finset.sum_nonneg fun b hb ↦
      green_nonneg (hG𝔻 b hb) (ball_subset_closedBall (hsub hw)))
    (w := mob c x) (mem_ball_zero_iff.2 (hwn.trans_lt hδ₁δ))).2
  have h0 : ∑ b ∈ G, green b 0 = ∑ a ∈ L.erase c, green a c := by
    rw [← mob_self c]; exact hsumG c hc𝔻
  rw [sub_zero, hsumG x hx, h0] at harnack
  have hS : 0 ≤ ∑ a ∈ L.erase c, green a c := Finset.sum_nonneg fun a ha ↦
    green_nonneg (h𝔻 a (Finset.mem_of_mem_erase ha)) (ball_subset_closedBall hc𝔻)
  have hfac : (δ / 2 + ‖mob c x‖) / (δ / 2 - ‖mob c x‖) ≤ 1 / θ := by
    have hpos : 0 < δ / 2 - ‖mob c x‖ := by linarith
    rw [div_le_div_iff₀ hpos hθ, one_mul]
    have h1 := mul_le_mul_of_nonneg_right hwn (by linarith : (0 : ℝ) ≤ 1 + θ)
    have h2 : δ₁ * (1 + θ) ≤ δ / 2 * (1 - θ) := by
      have := mul_nonneg (mul_nonneg hδ.le (sub_pos.2 hθ1).le) (sub_pos.2 hθ1).le
      rw [hδ₁]; linarith
    linarith
  have h3 := harnack.trans (mul_le_mul_of_nonneg_right hfac hS)
  rw [one_div_mul_eq_div, le_div_iff₀ hθ, mul_comm] at h3
  exact (mul_le_mul_of_nonneg_left hsum hθ.le).trans h3

/-- Third step of `exists_le_center`: the points with `ρ ≤ 1/2` or `ρ ≥ r` contribute a bounded
amount. -/
private theorem exists_sum_cut {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Finset ℂ, SepBy δ (L : Set ℂ) → ∀ r ∈ Ico (0 : ℝ) 1,
      (∀ a ∈ L, ‖a‖ ≤ r) → ∀ c ∈ L, ∑ a ∈ L.erase c, green a c ≤
        ∑ a ∈ L.filter (fun a ↦ 1 / 2 < rho a c ∧ rho a c < r), green a c + C := by
  obtain ⟨Ct, hCt, htail⟩ := exists_sum_tail_le hδ hδ1
  obtain ⟨Cs, hCs, hsq⟩ := exists_sum_sq_le hδ hδ1
  refine ⟨Ct / δ + 2 * Cs / δ, by positivity, fun L hL r hr hLr c hc ↦ ?_⟩
  have h𝔻 : ∀ a ∈ L, a ∈ 𝔻 := fun a ha ↦ hL.subset ha
  have hc𝔻 := h𝔻 c hc
  have hsep : ∀ G ⊆ L, SepBy δ (G : Set ℂ) := fun G hG ↦ hL.mono (Finset.coe_subset.2 hG)
  have hg : ∀ a ∈ L.erase c, green a c ≤ (1 - rho a c ^ 2) / δ := fun a ha ↦ by
    obtain ⟨hac, ha⟩ := Finset.mem_erase.1 ha
    exact green_le_of_le_rho (h𝔻 a ha) hc𝔻 hδ (hL.separated a ha c hc hac)
  set E := L.erase c
  set F₁ := E.filter fun a ↦ r ≤ rho a c with hF₁
  set F₂ := E.filter fun a ↦ rho a c ≤ 1 / 2 with hF₂
  set W := L.filter fun a ↦ 1 / 2 < rho a c ∧ rho a c < r
  have hEL : E ⊆ L := Finset.erase_subset _ _
  have h1 : ∑ a ∈ F₁, green a c ≤ Ct / δ := by
    have hF₁L : F₁ ⊆ L := (Finset.filter_subset _ _).trans hEL
    have hc1 : 0 < 1 - ‖c‖ := sub_pos.2 (mem_ball_zero_iff.1 hc𝔻)
    have h := htail F₁ (hsep _ hF₁L) r hr (fun a ha ↦ hLr a (hF₁L ha)) c hc𝔻 r
      ⟨hr.1, hr.2.le⟩
      (le_div_self (by linarith [hr.2]) hc1 (by linarith [norm_nonneg c]))
      fun a ha ↦ (Finset.mem_filter.1 ha).2
    refine le_trans (Finset.sum_le_sum fun a ha ↦ hg a (Finset.mem_filter.1 ha).1) ?_
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right h hδ.le
  have h2 : ∑ a ∈ F₂, green a c ≤ 2 * Cs / δ := by
    have h := hsq F₂ (hsep _ ((Finset.filter_subset _ _).trans hEL)) c hc𝔻
    have h' : ∑ a ∈ F₂, green a c ≤ ∑ a ∈ F₂, 2 * (1 - rho a c ^ 2) ^ 2 / δ := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      obtain ⟨haE, ha2⟩ := Finset.mem_filter.1 ha
      refine (hg a haE).trans (div_le_div_of_nonneg_right ?_ hδ.le)
      have h3 : 3 / 4 ≤ 1 - rho a c ^ 2 := by nlinarith [rho_nonneg a c]
      nlinarith
    rw [← Finset.sum_div, ← Finset.mul_sum] at h'
    exact h'.trans (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hsplit : ∀ a ∈ E, green a c ≤
      (if r ≤ rho a c then green a c else 0) + (if rho a c ≤ 1 / 2 then green a c else 0) +
        (if 1 / 2 < rho a c ∧ rho a c < r then green a c else 0) := by
    intro a ha
    have h0 := green_nonneg (h𝔻 a (hEL ha)) (ball_subset_closedBall hc𝔻)
    split_ifs <;> try linarith
    exact absurd ⟨not_le.1 ‹¬rho a c ≤ 1 / 2›, not_le.1 ‹¬r ≤ rho a c›⟩
      ‹¬(1 / 2 < rho a c ∧ rho a c < r)›
  have h3 := Finset.sum_le_sum hsplit
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter, ← hF₁, ← hF₂] at h3
  have h4 : ∑ a ∈ E.filter (fun a ↦ 1 / 2 < rho a c ∧ rho a c < r), green a c ≤
      ∑ a ∈ W, green a c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hEL) fun a ha _ ↦
      green_nonneg (h𝔻 a (Finset.mem_filter.1 ha).1) (ball_subset_closedBall hc𝔻)
  linarith

/-- If `D⁺(Λ) > β`, there are `r → 1` and centres `b` **in `Λ`** with
`∑_{1/2 < ρ(a, b) < r} G_a(b) ≥ β log (1 / (1 - r)) - C`. (The paper uses this on p. 921 without
comment.) -/
theorem exists_le_center (hΛ : IsSeparatedSeq Λ)
    (h : ENNReal.ofReal β < upperDensity Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ᶠ r in 𝓝[<] (1 : ℝ), ∃ b ∈ Λ, ∃ F : Finset ℂ,
      (∀ a ∈ F, a ∈ Λ ∧ 1 / 2 < rho a b ∧ rho a b < r) ∧
      β * Real.log (1 / (1 - r)) - C ≤ ∑ a ∈ F, green a b := by
  obtain ⟨δ, hδ, hδ1, hsep⟩ := hΛ.exists_sepBy
  set β₀ := max β 0 with hβ₀
  have hβ₀0 : 0 ≤ β₀ := le_max_right _ _
  have h₀ : ENNReal.ofReal β₀ < upperDensity Λ := by
    rwa [hβ₀, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  obtain ⟨y, hy1, hy2⟩ := exists_between h₀
  set β' := y.toReal with hβ'
  have hy : ENNReal.ofReal β' = y := ENNReal.ofReal_toReal hy2.ne_top
  have hββ' : β₀ < β' := by
    rw [← hy] at hy1
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hβ₀0).1 hy1
  have hβ'0 : 0 < β' := hβ₀0.trans_lt hββ'
  set θ := (β₀ + β') / (2 * β') with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hθβ : β₀ ≤ θ * β' := by
    have e : θ * β' = (β₀ + β') / 2 := by rw [hθ]; field_simp
    linarith
  obtain ⟨Cc, hCc, hcut⟩ := exists_sum_cut hδ hδ1
  have hlog : 0 ≤ Real.log (1 / (δ * (1 - θ) / 4)) := by
    have h1 : 0 < δ * (1 - θ) := mul_pos hδ (sub_pos.2 hθ1)
    have h2 : δ * (1 - θ) ≤ 1 := by nlinarith
    exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))
  set K := θ * (1 + Real.log (1 / (δ * (1 - θ) / 4))) + Cc with hK
  refine ⟨K, add_nonneg (mul_nonneg hθ0.le (by linarith)) hCc, ?_⟩
  rw [← hy] at hy2
  have h2 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ((frequently_lt_of_lt_limsup (h := hy2)).and_eventually (Ioo_mem_nhdsLT h2)).mono ?_
  rintro r ⟨hq, hr⟩
  have hr0 : 0 < r := by linarith [hr.1]
  obtain ⟨z, hq⟩ := lt_iSup_iff.1 hq
  obtain ⟨hz, hq⟩ := lt_iSup_iff.1 hq
  obtain ⟨F, hF, hFsum⟩ := exists_sum_of_lt_quotient hr0 hr.2 hβ'0.le hq
  have hF𝔻 : ∀ a ∈ F, a ∈ 𝔻 := fun a ha ↦ hΛ.subset (hF a ha).1
  set L := F.image (mob z) with hL
  have hLsep : SepBy δ (L : Set ℂ) := by
    refine (hsep.image_mob hz).mono ?_
    rw [hL, Finset.coe_image]
    exact image_mono fun a ha ↦ (hF a ha).1
  have hLr : ∀ b ∈ L, ‖b‖ ≤ r := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact (norm_mob' z a).trans_le (hF a ha).2.le
  have hT : β' * Real.log (1 / (1 - r)) < ∑ b ∈ L, (1 - ‖b‖) := by
    rw [hL, Finset.sum_image ((mob_injOn hz).mono hF𝔻)]
    simpa only [norm_mob'] using hFsum
  have hℓ := log_one_div_one_sub_pos ⟨hr0, hr.2⟩
  obtain ⟨c, hc, hcsum⟩ := exists_center_sum hLsep hδ hδ1 hθ0 hθ1
    ((mul_pos hβ'0 hℓ).trans hT)
  have hcut' := hcut L hLsep r ⟨hr0.le, hr.2⟩ hLr c hc
  set W := L.filter fun a ↦ 1 / 2 < rho a c ∧ rho a c < r
  have hW𝔻 : ∀ a ∈ W, a ∈ 𝔻 := fun a ha ↦ hLsep.subset (Finset.mem_of_mem_filter a ha)
  have hc𝔻 : c ∈ 𝔻 := hLsep.subset hc
  have hback : ∀ b ∈ L, mob z b ∈ Λ := fun b hb ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [mob_mob hz (ball_subset_closedBall (hF𝔻 a ha))]
    exact (hF a ha).1
  refine ⟨mob z c, hback c hc, W.image (mob z), fun b hb ↦ ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    refine ⟨hback a (Finset.mem_of_mem_filter a ha), ?_⟩
    rw [rho_mob_mob hz (hW𝔻 a ha) hc𝔻]
    exact (Finset.mem_filter.1 ha).2
  · rw [Finset.sum_image ((mob_injOn hz).mono hW𝔻),
      Finset.sum_congr rfl fun a ha ↦ green_mob_mob hz (hW𝔻 a ha) hc𝔻]
    have h1 : β * Real.log (1 / (1 - r)) ≤ θ * (β' * Real.log (1 / (1 - r))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hθβ) hℓ.le
    have h3 := mul_le_mul_of_nonneg_left hT.le hθ0.le
    rw [hK]
    linarith

end HMD

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.NyquistDensity
public import DensitiesHarmonicMeasure.PaleyWiener

/-!
# The Beurling–Malliavin density (M04)

The elementary properties of the density of Section 2.1, with the size `∑ (b_k - a_k)²/(1 + a_k)²`,
and the reason why the printed size `∑ (b_k - a_k)²/a_k²` cannot be used.

## Implementation notes

Theorem 2.1 of the paper (Beurling–Malliavin) is quoted there and is not formalized; only the
properties of the density are. For the lattice `ℤ / D` and `A > D` the components of `S_A` are
computed explicitly (`connectedComponentIn_eq_cell`).
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {D τ : ℝ}

/-- The claim of section 1: if `S_A(L)` has finite size, then `L` has upper density at most `A`. -/
private theorem eventually_ncard_le {L : Set ℝ} {A A' : ℝ} (hL : ∀ r : ℝ, (L ∩ Ioc 0 r).Finite)
    (hA : 0 < A) (hsize : bmSize (bmSet A L) < ∞) (hAA' : A < A') :
    ∀ᶠ r : ℝ in atTop, ((L ∩ Ioc 0 r).ncard : ℝ) ≤ A' * r := by
  by_contra hcon
  rw [not_eventually] at hcon
  have hS : bmSet A L = Ioi 0 := by
    refine Subset.antisymm (fun t ht ↦ ht.1) fun t (ht : 0 < t) ↦ ⟨ht, ?_⟩
    obtain ⟨s, hs, hts, hns⟩ := (hcon.and_eventually ((eventually_gt_atTop t).and
      (eventually_ge_atTop (((L ∩ Ioc 0 t).ncard : ℝ) / (A' - A))))).exists
    rw [div_le_iff₀ (sub_pos.2 hAA')] at hns
    rw [not_le] at hs
    refine ⟨s, hts, ?_⟩
    have hfin : (L ∩ Ioc t s).Finite :=
      (hL s).subset (inter_subset_inter_right L (Ioc_subset_Ioc_left ht.le))
    have hsplit : (L ∩ Ioc 0 s).ncard ≤ (L ∩ Ioc 0 t).ncard + (L ∩ Ioc t s).ncard := by
      rw [← Ioc_union_Ioc_eq_Ioc ht.le hts.le, inter_union_distrib_left]
      exact ncard_union_le _ _
    have hsplit' : ((L ∩ Ioc 0 s).ncard : ℝ)
        ≤ (L ∩ Ioc 0 t).ncard + (L ∩ Ioc t s).ncard := by exact_mod_cast hsplit
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    have hAt : 0 < A * t := mul_pos hA ht
    have hlt : A * (s - t) < (L ∩ Ioc t s).ncard := by linarith
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg hA.le (sub_pos.2 hts).le)).2 hlt
  have hcomp : connectedComponentIn (Ioi (0 : ℝ)) 1 = Ioi 0 :=
    Subset.antisymm (connectedComponentIn_subset _ _)
      (isPreconnected_Ioi.subset_connectedComponentIn (mem_Ioi.2 one_pos) Subset.rfl)
  have htop : ediam (Ioi (0 : ℝ)) = ∞ := by
    by_contra h
    exact not_bddAbove_Ioi (0 : ℝ) (isBounded_iff_ediam_ne_top.2 h).bddAbove
  refine hsize.ne (top_unique ?_)
  rw [hS, bmSize]
  refine le_of_eq_of_le ?_ (le_tsum _ ⟨Ioi 0, 1, mem_Ioi.2 one_pos, hcomp.symm⟩)
  simp [htop, csInf_Ioi]

/-- A set of positive numbers with `D_BM < a` has at most `a r` points in `(0, r]` for large `r`. -/
private theorem eventually_ncard_le_of_lt {L : Set ℝ} {a : ℝ}
    (hL : ∀ r : ℝ, (L ∩ Ioc 0 r).Finite) (h : bmDensityPos L < ENNReal.ofReal a) :
    ∀ᶠ r : ℝ in atTop, ((L ∩ Ioc 0 r).ncard : ℝ) ≤ a * r := by
  simp only [bmDensityPos, iInf_lt_iff] at h
  obtain ⟨A, hA, hsize, hAa⟩ := h
  exact eventually_ncard_le hL hA hsize (ENNReal.ofReal_lt_ofReal_iff'.1 hAa).1

/-- `D_BM(Λ) ≥ D̄(Λ)` (p. 68), for sequences without finite accumulation points. -/
theorem classicalDensity_le_bmDensity (hΛ : ∀ r : ℝ, (Λ ∩ Icc (-r) r).Finite) :
    classicalDensity Λ ≤ bmDensity Λ := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  set a := c.toReal with ha
  have hca : c = ENNReal.ofReal a := (ENNReal.ofReal_toReal hc').symm
  rw [hca] at hc ⊢
  rw [bmDensity, max_lt_iff] at hc
  set P := Λ ∩ Ioi 0
  set N := (fun x ↦ -x) '' (Λ ∩ Iio 0)
  have hPfin : ∀ r : ℝ, (P ∩ Ioc 0 r).Finite := fun r ↦ by
    refine (hΛ r).subset fun x hx ↦ ⟨hx.1.1, ?_, hx.2.2⟩
    linarith [hx.2.1, hx.2.2]
  have hNfin : ∀ r : ℝ, (N ∩ Ioc 0 r).Finite := fun r ↦ by
    refine ((hΛ r).image fun x ↦ -x).subset ?_
    rintro _ ⟨⟨y, hy, rfl⟩, h1, h2⟩
    exact ⟨y, ⟨hy.1, by linarith, by linarith⟩, rfl⟩
  rw [classicalDensity, ← (tendsto_ofReal_add_mul_inv a 2⁻¹).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ncard_le_of_lt hPfin hc.1,
    eventually_ncard_le_of_lt hNfin hc.2] with r hr hp hn
  have hsub : Λ ∩ Icc (-r) r ⊆
      insert 0 ((P ∩ Ioc 0 r) ∪ (fun x ↦ -x) '' (N ∩ Ioc 0 r)) := by
    rintro x ⟨hx, h1, h2⟩
    rcases lt_trichotomy x 0 with h | h | h
    · refine Or.inr (Or.inr ⟨-x, ⟨⟨x, ⟨hx, h⟩, rfl⟩, by linarith, by linarith⟩, neg_neg x⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨⟨hx, h⟩, h, h2⟩)
  have hcard : (Λ ∩ Icc (-r) r).ncard ≤ (P ∩ Ioc 0 r).ncard + (N ∩ Ioc 0 r).ncard + 1 := by
    refine (ncard_le_ncard hsub (((hPfin r).union ((hNfin r).image _)).insert _)).trans
      ((ncard_insert_le _ _).trans (Nat.add_le_add_right ?_ _))
    exact (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_image_le (hNfin r)) _)
  have hcard' : ((Λ ∩ Icc (-r) r).ncard : ℝ)
      ≤ (P ∩ Ioc 0 r).ncard + (N ∩ Ioc 0 r).ncard + 1 := by exact_mod_cast hcard
  have h2r : 0 < 2 * r := by linarith
  rw [← (hΛ r).cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos h2r]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ h2r]
  have e : (a + 2⁻¹ * r⁻¹) * (2 * r) = 2 * (a * r) + 1 := by field_simp
  linarith

/-- The size of a bounded set of positive numbers is finite. -/
private theorem bmSize_lt_top_of_subset {S : Set ℝ} {B : ℝ} (hS : S ⊆ Ioo 0 B) :
    bmSize S < ∞ := by
  have hsub : ∀ I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
      (I : Set ℝ) ⊆ Ioo 0 B := by
    rintro ⟨I, t, ht, rfl⟩
    exact (connectedComponentIn_subset _ _).trans hS
  have hord : ∀ I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
      (I : Set ℝ).OrdConnected := by
    rintro ⟨I, t, ht, rfl⟩
    exact isPreconnected_connectedComponentIn.ordConnected
  have hdisj : Pairwise (Function.onFun Disjoint
      fun I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t} ↦ (I : Set ℝ)) := by
    rintro ⟨I, t, ht, rfl⟩ ⟨J, u, hu, rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' ↦ hne (Subtype.ext ?_)
    exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hx').symm
  have hediam : ∀ I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
      ediam (I : Set ℝ) ≤ volume (I : Set ℝ) := by
    intro I
    refine ediam_le fun x hx y hy ↦ ?_
    rw [edist_dist, Real.dist_eq]
    rcases le_total x y with h | h
    · refine le_of_eq_of_le ?_ (measure_mono ((hord I).out hx hy))
      rw [Real.volume_Icc, abs_sub_comm, abs_of_nonneg (by linarith)]
    · refine le_of_eq_of_le ?_ (measure_mono ((hord I).out hy hx))
      rw [Real.volume_Icc, abs_of_nonneg (by linarith)]
  have hsum : ∑' I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
      ediam (I : Set ℝ) ≤ ENNReal.ofReal B := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun F ↦ (Finset.sum_le_sum fun I _ ↦ hediam I).trans ?_
    rw [← measure_biUnion_finset (hdisj.set_pairwise _) fun I _ ↦ (hord I).measurableSet]
    refine (measure_mono (iUnion₂_subset fun I _ ↦ hsub I)).trans ?_
    rw [Real.volume_Ioo, sub_zero]
  have hterm : ∀ I : {I : Set ℝ | ∃ t ∈ S, I = connectedComponentIn S t},
      (ediam (I : Set ℝ) / ENNReal.ofReal (1 + sInf (I : Set ℝ))) ^ 2
        ≤ ENNReal.ofReal B * ediam (I : Set ℝ) := by
    intro I
    have h0 : 0 ≤ sInf (I : Set ℝ) := Real.sInf_nonneg fun x hx ↦ (hsub I hx).1.le
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + sInf (I : Set ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have h2 : ediam (I : Set ℝ) ≤ ENNReal.ofReal B := by
      refine (hediam I).trans ((measure_mono (hsub I)).trans ?_)
      rw [Real.volume_Ioo, sub_zero]
    have h3 : ediam (I : Set ℝ) / ENNReal.ofReal (1 + sInf (I : Set ℝ)) ≤ ediam (I : Set ℝ) := by
      refine (ENNReal.div_le_div_left h1 _).trans_eq ?_
      rw [div_one]
    rw [sq]
    exact mul_le_mul' (h3.trans h2) h3
  refine (tsum_le_tsum hterm).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsum.trans_lt ENNReal.ofReal_lt_top)

/-- A finite set of positive numbers has density zero. -/
private theorem bmDensityPos_eq_zero_of_finite {L : Set ℝ} (hL : L.Finite) :
    bmDensityPos L = 0 := by
  obtain ⟨B, hB⟩ := hL.bddAbove
  have hsize : ∀ A : ℝ, 0 < A → bmSize (bmSet A L) < ∞ := by
    intro A _
    refine bmSize_lt_top_of_subset (B := B) fun t ⟨ht, s, _, hlt⟩ ↦ ⟨ht, ?_⟩
    have hne : (L ∩ Ioc t s).Nonempty := by
      rw [← encard_pos, ← ENat.toENNReal_lt, ENat.toENNReal_zero]
      exact bot_le.trans_lt hlt
    obtain ⟨x, hx, hxt, -⟩ := hne
    exact hxt.trans_le (hB hx)
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add]
  refine iInf_le_of_le (ε : ℝ) (iInf₂_le_of_le (NNReal.coe_pos.2 hε) (hsize _ hε) ?_)
  rw [ENNReal.ofReal_coe_nnreal]

/-- Finite sets have density zero. -/
theorem bmDensity_eq_zero_of_finite (hΛ : Λ.Finite) : bmDensity Λ = 0 := by
  rw [bmDensity, bmDensityPos_eq_zero_of_finite (hΛ.inter_of_left _),
    bmDensityPos_eq_zero_of_finite ((hΛ.inter_of_left _).image _), max_self]

/-- The positive part `{1 / D, 2 / D, …}` of the lattice `ℤ / D`. -/
private def posLattice (D : ℝ) : Set ℝ := range fun k : ℕ ↦ ((k : ℝ) + 1) / D

/-- The components of `bmSet A (posLattice D)` for `A > D`: intervals of length `1 / A` that end at
the points of the lattice. -/
private def cell (D A : ℝ) (k : ℕ) : Set ℝ := Ioo (((k : ℝ) + 1) / D - A⁻¹) (((k : ℝ) + 1) / D)

/-- The cell that ends at `(k + 1) / D` does not reach the point `k / D`. -/
private theorem div_lt_cell_left {A : ℝ} (hD : 0 < D) (hDA : D < A) (k : ℕ) :
    (k : ℝ) / D < ((k : ℝ) + 1) / D - A⁻¹ := by
  have := inv_strictAnti₀ hD hDA
  rw [add_div, one_div]
  linarith

/-- The cells are contained in `bmSet A (posLattice D)`. -/
private theorem cell_subset_bmSet {A : ℝ} (hD : 0 < D) (hDA : D < A) (k : ℕ) :
    cell D A k ⊆ bmSet A (posLattice D) := by
  have hA : 0 < A := hD.trans hDA
  intro t ht
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ((div_lt_cell_left hD hDA k).trans ht.1)
  refine ⟨ht0, ((k : ℝ) + 1) / D, ht.2, ?_⟩
  have h1 : (1 : ℕ∞) ≤ (posLattice D ∩ Ioc t (((k : ℝ) + 1) / D)).encard :=
    one_le_encard_iff_nonempty.2 ⟨_, ⟨k, rfl⟩, ht.2, le_rfl⟩
  refine lt_of_lt_of_le ?_ (ENat.toENNReal_le.2 h1)
  rw [ENat.toENNReal_one, ENNReal.ofReal_lt_one]
  have h2 : ((k : ℝ) + 1) / D - t < A⁻¹ := by linarith [ht.1]
  have h3 := mul_lt_mul_of_pos_left h2 hA
  rwa [mul_inv_cancel₀ hA.ne'] at h3

/-- A point `t` of `bmSet A (posLattice D)` is in the cell with index `⌊D t⌋`. -/
private theorem mem_cell_of_mem_bmSet {A t : ℝ} (hD : 0 < D) (hDA : D < A)
    (ht : t ∈ bmSet A (posLattice D)) : t ∈ cell D A ⌊D * t⌋₊ := by
  have hA : 0 < A := hD.trans hDA
  obtain ⟨ht0, s, hts, hlt⟩ := ht
  have hs0 : 0 < s := ht0.trans hts
  set k := ⌊D * t⌋₊
  set m := ⌊D * s⌋₊
  have hsub : posLattice D ∩ Ioc t s ⊆
      (fun i : ℕ ↦ ((i : ℝ) + 1) / D) '' (Finset.Ico k m : Set ℕ) := by
    rintro _ ⟨⟨i, rfl⟩, h1, h2⟩
    refine ⟨i, ?_, rfl⟩
    rw [lt_div_iff₀' hD] at h1
    rw [div_le_iff₀' hD] at h2
    rw [Finset.coe_Ico, mem_Ico]
    constructor
    · have : k < i + 1 := (Nat.floor_lt (by positivity)).2 (by exact_mod_cast h1)
      lia
    · have : i + 1 ≤ m := Nat.le_floor (by exact_mod_cast h2)
      lia
  have hcard : (posLattice D ∩ Ioc t s).encard ≤ ((m - k : ℕ) : ℕ∞) := by
    refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans_eq ?_)
    rw [encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  have h1 := hlt.trans_le (ENat.toENNReal_le.2 hcard)
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg hA.le (sub_pos.2 hts).le)] at h1
  have hkm : k ≤ m := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hts.le hD.le)
  rw [Nat.cast_sub hkm] at h1
  have htk : t < ((k : ℝ) + 1) / D := by
    rw [lt_div_iff₀' hD]; exact Nat.lt_floor_add_one _
  refine ⟨?_, htk⟩
  have hms : (m : ℝ) / D ≤ s := by
    rw [div_le_iff₀' hD]; exact Nat.floor_le (mul_nonneg hD.le hs0.le)
  have hkm1 : (k : ℝ) + 1 ≤ m := by
    have h2 : (k : ℝ) < m := by
      have := mul_pos hA (sub_pos.2 hts)
      linarith
    exact_mod_cast h2
  have h3 : (m : ℝ) - k - 1 ≤ A * ((m : ℝ) / D - ((k : ℝ) + 1) / D) := by
    have e : A * ((m : ℝ) / D - ((k : ℝ) + 1) / D) = A / D * ((m : ℝ) - k - 1) := by ring
    rw [e]
    exact le_mul_of_one_le_left (by linarith) ((one_le_div hD).2 hDA.le)
  have h4 : A * (((k : ℝ) + 1) / D - t) < 1 := by
    have h5 := mul_le_mul_of_nonneg_left hms hA.le
    linarith
  have h6 : ((k : ℝ) + 1) / D - t < A⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀' hA]; exact h4
  linarith

/-- The components of `bmSet A (posLattice D)` are cells. -/
private theorem connectedComponentIn_eq_cell {A t : ℝ} (hD : 0 < D) (hDA : D < A)
    (ht : t ∈ bmSet A (posLattice D)) :
    connectedComponentIn (bmSet A (posLattice D)) t = cell D A ⌊D * t⌋₊ := by
  set k := ⌊D * t⌋₊ with hk
  have htk := mem_cell_of_mem_bmSet hD hDA ht
  rw [← hk] at htk
  refine Subset.antisymm (fun u hu ↦ ?_)
    (isPreconnected_Ioo.subset_connectedComponentIn htk (cell_subset_bmSet hD hDA k))
  have huS := connectedComponentIn_subset _ _ hu
  have hu' := mem_cell_of_mem_bmSet hD hDA huS
  set j := ⌊D * u⌋₊ with hj
  have hord : (connectedComponentIn (bmSet A (posLattice D)) t).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  have htI := mem_connectedComponentIn ht
  -- a lattice point between `t` and `u` would belong to `S_A`
  have hno : ∀ i l : ℕ, i < l → ∀ v ∈ cell D A i, ∀ w ∈ cell D A l,
      Icc v w ⊆ connectedComponentIn (bmSet A (posLattice D)) t → False := by
    intro i l hil v hv w hw hI
    have h1 : ((i : ℝ) + 1) / D ≤ (l : ℝ) / D := by
      refine div_le_div_of_nonneg_right ?_ hD.le
      exact_mod_cast hil
    have h2 : ((i : ℝ) + 1) / D ∈ bmSet A (posLattice D) :=
      connectedComponentIn_subset _ _
        (hI ⟨hv.2.le, h1.trans ((div_lt_cell_left hD hDA l).trans hw.1).le⟩)
    have h3 := mem_cell_of_mem_bmSet hD hDA h2
    rw [mul_div_cancel₀ _ hD.ne', ← Nat.cast_add_one, Nat.floor_natCast] at h3
    have h4 := h3.1
    have h5 := div_lt_cell_left hD hDA (i + 1)
    linarith
  rcases lt_trichotomy j k with h | h | h
  · exact (hno j k h u hu' t htk (hord.out hu htI)).elim
  · rwa [h] at hu'
  · exact (hno k j h t htk u hu' (hord.out htI hu)).elim

/-- The contribution of a cell to the size of `bmSet A (posLattice D)`. -/
private theorem sq_ediam_cell_div_le {A : ℝ} (hD : 0 < D) (hDA : D < A) (k : ℕ) :
    (ediam (cell D A k) / ENNReal.ofReal (1 + sInf (cell D A k))) ^ 2
      ≤ ENNReal.ofReal ((A⁻¹ / min 1 D⁻¹) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  have hA : 0 < A := hD.trans hDA
  set c₀ : ℝ := min 1 D⁻¹
  have hc₀0 : 0 < c₀ := lt_min one_pos (inv_pos.2 hD)
  have hlen : ((k : ℝ) + 1) / D - A⁻¹ < ((k : ℝ) + 1) / D := by
    have := inv_pos.2 hA
    linarith
  have h1 : c₀ * ((k : ℝ) + 1) ≤ 1 + (((k : ℝ) + 1) / D - A⁻¹) := by
    have h2 : c₀ ≤ 1 := min_le_left _ _
    have h3 : c₀ * k ≤ (k : ℝ) / D := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg k)
    linarith [div_lt_cell_left hD hDA k]
  have h4 : 0 < c₀ * ((k : ℝ) + 1) := by positivity
  simp only [cell, Real.ediam_Ioo, csInf_Ioo hlen, sub_sub_cancel]
  rw [← ENNReal.ofReal_div_of_pos (h4.trans_le h1), ← ENNReal.ofReal_pow
    (div_nonneg (inv_nonneg.2 hA.le) (h4.trans_le h1).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : (A⁻¹ / c₀) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) = (A⁻¹ / (c₀ * ((k : ℝ) + 1))) ^ 2 := by
    rw [Nat.cast_add_one, div_pow, div_pow, mul_pow]; field_simp
  rw [e]
  exact pow_le_pow_left₀ (div_nonneg (inv_nonneg.2 hA.le) (h4.trans_le h1).le)
    (div_le_div_of_nonneg_left (inv_nonneg.2 hA.le) h4 h1) 2

/-- The density of the positive part of the lattice `ℤ / D` is at most `D`. -/
private theorem bmDensityPos_lattice_le (hD : 0 < D) :
    bmDensityPos (posLattice D) ≤ ENNReal.ofReal D := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  set A := c.toReal with hAc
  have hDA : D < A := (ENNReal.ofReal_lt_iff_lt_toReal hD.le hc').1 hc
  have hcomp : ∀ I : {I : Set ℝ | ∃ t ∈ bmSet A (posLattice D),
      I = connectedComponentIn (bmSet A (posLattice D)) t}, ∃ k : ℕ, (I : Set ℝ) = cell D A k := by
    rintro ⟨I, t, ht, rfl⟩
    exact ⟨_, connectedComponentIn_eq_cell hD hDA ht⟩
  choose κ hκ using hcomp
  have hinj : Function.Injective κ := fun I J h ↦
    Subtype.ext ((hκ I).trans ((congrArg (cell D A) h).trans (hκ J).symm))
  have hsize : bmSize (bmSet A (posLattice D)) < ∞ := by
    have hsum : Summable fun k : ℕ ↦
        (A⁻¹ / min 1 D⁻¹) ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
    have h1 : bmSize (bmSet A (posLattice D)) ≤ ∑' k : ℕ,
        (ediam (cell D A k) / ENNReal.ofReal (1 + sInf (cell D A k))) ^ 2 := by
      refine le_of_eq_of_le (tsum_congr fun I ↦ by rw [← hκ I])
        (tsum_comp_le_tsum_of_injective hinj
          fun k ↦ (ediam (cell D A k) / ENNReal.ofReal (1 + sInf (cell D A k))) ^ 2)
    refine (h1.trans (tsum_le_tsum (sq_ediam_cell_div_le hD hDA))).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  refine iInf_le_of_le A (iInf₂_le_of_le (hD.trans hDA) hsize ?_)
  rw [hAc, ENNReal.ofReal_toReal hc']

/-- The lattice `ℤ / D` has density `D`. -/
theorem bmDensity_lattice (hD : 0 < D) :
    bmDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D := by
  set Λ := range fun k : ℤ ↦ (k : ℝ) / D with hΛ
  have hfin : ∀ r : ℝ, (Λ ∩ Icc (-r) r).Finite := by
    intro r
    refine ((finite_Icc ⌈-(D * r)⌉ ⌊D * r⌋).image fun k : ℤ ↦ (k : ℝ) / D).subset ?_
    rintro _ ⟨⟨k, rfl⟩, h1, h2⟩
    rw [le_div_iff₀' hD, mul_neg] at h1
    rw [div_le_iff₀' hD] at h2
    exact ⟨k, ⟨Int.ceil_le.2 h1, Int.le_floor.2 h2⟩, rfl⟩
  refine le_antisymm ?_ (le_trans ?_ (classicalDensity_le_bmDensity hfin))
  · have hP : Λ ∩ Ioi 0 = posLattice D := by
      ext x
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        rw [mem_Ioi, div_pos_iff_of_pos_right hD, Int.cast_pos] at hk
        refine ⟨(k - 1).toNat, ?_⟩
        have h1 : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by lia)
        have h2 : (((k - 1).toNat : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast h1
        simp only [h2, sub_add_cancel]
      · rintro ⟨k, rfl⟩
        refine ⟨⟨(k : ℤ) + 1, by push_cast; rfl⟩, ?_⟩
        rw [mem_Ioi]
        positivity
    have hN : (fun x ↦ -x) '' (Λ ∩ Iio 0) = Λ ∩ Ioi 0 := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨k, rfl⟩, hk⟩, rfl⟩
        exact ⟨⟨-k, by push_cast; ring⟩, neg_pos.2 hk⟩
      · rintro ⟨⟨k, rfl⟩, hk⟩
        refine ⟨-((k : ℝ) / D), ⟨⟨-k, by push_cast; ring⟩, neg_neg_of_pos hk⟩, neg_neg _⟩
    rw [bmDensity, hN, max_self, hP]
    exact bmDensityPos_lattice_le hD
  · rw [classicalDensity, ← (tendsto_ofReal_add_mul_inv D (-2⁻¹)).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h2r : 0 < 2 * r := by linarith
    have hsub : Λ ∩ Ioo (-r) (2 * r + -r) ⊆ Λ ∩ Icc (-r) r := by
      refine inter_subset_inter_right _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ?_))
      linarith
    have h2 := (abs_le.1 (abs_ncard_lattice_sub_le hD h2r (-r))).1
    rw [← hΛ] at h2
    have h3 : (D * (2 * r) - 1) ≤ ((Λ ∩ Icc (-r) r).ncard : ℝ) := by
      have h4 : ((Λ ∩ Ioo (-r) (2 * r + -r)).ncard : ℝ) ≤ (Λ ∩ Icc (-r) r).ncard := by
        exact_mod_cast ncard_le_ncard hsub (hfin r)
      linarith
    rw [← (hfin r).cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos h2r]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ h2r]
    have e : (D + -2⁻¹ * r⁻¹) * (2 * r) = D * (2 * r) - 1 := by
      field_simp
      ring
    linarith

/-- With the denominators `a_k²` of the printed definition Theorem 2.1 fails: a sequence that is not
a uniqueness set can have an arbitrarily large density, because of one point near the origin. -/
theorem bmDensityPosPrinted_counterexample (hτ : 0 < τ) (M : ℝ) :
    ∃ Λ : Set ℝ, Λ ⊆ Ioi 0 ∧ Λ.Infinite ∧ IsSeparatedReal Λ ∧ ¬ IsUniquenessPW τ Λ ∧
      ENNReal.ofReal M < bmDensityPosPrinted Λ := by
  obtain ⟨N, hN1, hNτ⟩ : ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ)⁻¹ ≤ τ := by
    refine ⟨⌈τ⁻¹⌉₊ + 1, Nat.le_add_left _ _, inv_le_of_inv_le₀ hτ ?_⟩
    rw [Nat.cast_add_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := one_pos.trans_le hN
  set x : ℝ := (max M 0 + 2)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 2⁻¹ := inv_anti₀ two_pos (le_add_of_nonneg_left (le_max_right _ _))
  have hMx : M < x⁻¹ := by
    rw [hx, inv_inv]
    linarith [le_max_left M 0]
  set g₀ : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) * N with hg₀
  set Λ : Set ℝ := insert x (range g₀)
  have hg : ∀ k, 2 ≤ g₀ k := fun k ↦ by
    have h1 : (2 : ℝ) * 1 ≤ ((k : ℝ) + 2) * N :=
      mul_le_mul (le_add_of_nonneg_left (Nat.cast_nonneg k)) hN zero_le_one (by positivity)
    simpa using h1
  have hpos : Λ ⊆ Ioi 0 := by
    rintro a (rfl | ⟨k, rfl⟩)
    · exact hx0
    · exact two_pos.trans_le (hg k)
  refine ⟨Λ, hpos, ?_, ⟨1, one_pos, ?_⟩, ?_, ?_⟩
  · refine (infinite_range_of_injective fun a b h ↦ ?_).mono (subset_insert _ _)
    exact_mod_cast add_right_cancel (mul_right_cancel₀ hN0.ne' h)
  · rintro a (rfl | ⟨k, rfl⟩) b (rfl | ⟨l, rfl⟩) hab
    · exact absurd rfl hab
    · rw [abs_sub_comm]
      exact le_trans (by linarith [hg l]) (le_abs_self _)
    · exact le_trans (by linarith [hg k]) (le_abs_self _)
    · have hkl : (k : ℤ) - l ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h ↦ hab (by rw [Int.ofNat_inj.1 h])
      have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by exact_mod_cast Int.one_le_abs hkl
      have h2 : g₀ k - g₀ l = ((k : ℝ) - l) * N := by simp only [hg₀]; ring
      rw [h2, abs_mul, abs_of_pos hN0]
      exact one_le_mul_of_one_le_of_one_le h1 hN
  · intro huniq
    obtain ⟨s, hs, hs0, hsk⟩ := exists_sinc (inv_pos.2 hN0)
    have hzero : ∀ k : ℤ, k ≠ 0 → s (((k : ℝ) * N : ℝ) : ℂ) = 0 := fun k hk ↦ by
      have := hsk k hk
      rwa [div_inv_eq_mul] at this
    have hsN : s ((N : ℝ) : ℂ) = 0 := by simpa using hzero 1 one_ne_zero
    obtain ⟨g, hgm, hgx, hgz⟩ := (hs.mono hNτ).exists_replace_zero hsN (x : ℂ)
    have hg0 : g = 0 := by
      refine huniq g hgm ?_
      rintro a (rfl | ⟨k, rfl⟩)
      · exact hgx
      have hne : ((g₀ k : ℝ) : ℂ) ≠ ((N : ℝ) : ℂ) := by
        rw [Ne, ofReal_inj]
        have h1 : (N : ℝ) < g₀ k := by
          have h2 : (1 : ℝ) * N < ((k : ℝ) + 2) * N := by
            refine mul_lt_mul_of_pos_right ?_ hN0
            linarith [Nat.cast_nonneg (α := ℝ) k]
          simpa using h2
        exact h1.ne'
      have h3 : s ((g₀ k : ℝ) : ℂ) = 0 := by
        have := hzero ((k : ℤ) + 2) (by lia)
        simpa [hg₀] using this
      rw [hgz _ hne, h3, zero_mul]
    have hN' : ((N : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hN0.ne'
    have h0 := hgz 0 hN'.symm
    rw [hg0, Pi.zero_apply, hs0, one_mul, zero_sub, zero_sub, neg_div_neg_eq] at h0
    exact div_ne_zero (ofReal_ne_zero.2 hx0.ne') hN' h0.symm
  · refine ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hx0)).2 hMx).trans_le
      (le_iInf fun A ↦ le_iInf fun hA ↦ le_iInf fun hsize ↦ ENNReal.ofReal_le_ofReal ?_)
    by_contra hcon
    rw [not_le, inv_eq_one_div, lt_div_iff₀ hx0] at hcon
    have hS : Ioo 0 x ⊆ bmSet A Λ := by
      intro t ht
      refine ⟨ht.1, x, ht.2, ?_⟩
      have h1 : (1 : ℕ∞) ≤ (Λ ∩ Ioc t x).encard :=
        one_le_encard_iff_nonempty.2 ⟨x, mem_insert _ _, ht.2, le_rfl⟩
      refine lt_of_lt_of_le ?_ (ENat.toENNReal_le.2 h1)
      rw [ENat.toENNReal_one, ENNReal.ofReal_lt_one]
      have h2 := mul_le_mul_of_nonneg_left (sub_le_self x ht.1.le) hA.le
      exact h2.trans_lt hcon
    have hmid : x / 2 ∈ Ioo 0 x := ⟨half_pos hx0, half_lt_self hx0⟩
    set I := connectedComponentIn (bmSet A Λ) (x / 2) with hI
    have hsubI : Ioo 0 x ⊆ I := isPreconnected_Ioo.subset_connectedComponentIn hmid hS
    have hInf : sInf I = 0 := by
      have hlow : ∀ t ∈ I, 0 ≤ t := fun t ht ↦ (connectedComponentIn_subset _ _ ht).1.le
      refine le_antisymm ?_ (le_csInf ⟨_, hsubI hmid⟩ hlow)
      refine (csInf_le_csInf ⟨0, hlow⟩ (nonempty_Ioo.2 hx0) hsubI).trans_eq (csInf_Ioo hx0)
    have hediam : ediam I ≠ 0 := by
      refine (lt_of_lt_of_le ?_ (ediam_mono hsubI)).ne'
      rw [Real.ediam_Ioo, sub_zero]
      exact ENNReal.ofReal_pos.2 hx0
    refine hsize.ne (top_unique ?_)
    refine le_of_eq_of_le ?_ (le_tsum _ ⟨I, x / 2, hS hmid, hI⟩)
    simp [hInf, ENNReal.div_zero hediam]

end DHM

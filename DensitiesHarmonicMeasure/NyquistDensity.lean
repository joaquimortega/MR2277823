/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Separated

/-!
# The Beurling–Nyquist densities (M03)

The densities are limits, the extrema in their definition are attained, and a separated sequence
can be compared with a lattice: this is how the densities are used in the proofs of Theorems 2.2
and 2.3.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace DHM

variable {Λ : Set ℝ} {D r : ℝ}

/-- The smallest number of points of `Λ` in an open interval of length `r`. -/
private def minCount (Λ : Set ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)

/-- The largest number of points of `Λ` in an open interval of length `r`. -/
private def maxCount (Λ : Set ℝ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)

/-- `lowerCount` in terms of `minCount`. -/
private theorem lowerCount_eq (hr : 0 < r) : lowerCount Λ r = minCount Λ r / ENNReal.ofReal r := by
  have h : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [lowerCount, minCount, ENNReal.iInf_div_of_ne h ENNReal.ofReal_ne_top]

/-- `upperCount` in terms of `maxCount`. -/
private theorem upperCount_eq : upperCount Λ r = maxCount Λ r / ENNReal.ofReal r := by
  rw [upperCount, maxCount, ENNReal.iSup_div]

/-- Longer intervals contain more points: `minCount`. -/
private theorem minCount_mono : Monotone (minCount Λ) := fun r s h ↦
  iInf_mono fun x ↦ by
    have : Ioo x (r + x) ⊆ Ioo x (s + x) := Ioo_subset_Ioo_right (by linarith)
    exact_mod_cast encard_le_encard (inter_subset_inter_right Λ this)

/-- Longer intervals contain more points: `maxCount`. -/
private theorem maxCount_mono : Monotone (maxCount Λ) := fun r s h ↦
  iSup_mono fun x ↦ by
    have : Ioo x (r + x) ⊆ Ioo x (s + x) := Ioo_subset_Ioo_right (by linarith)
    exact_mod_cast encard_le_encard (inter_subset_inter_right Λ this)

/-- `minCount` is superadditive in the length. -/
private theorem minCount_add_le {s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    minCount Λ r + minCount Λ s ≤ minCount Λ (r + s) := by
  refine le_iInf fun x ↦ ?_
  have hd : Disjoint (Λ ∩ Ioo x (r + x)) (Λ ∩ Ioo (r + x) (s + (r + x))) :=
    disjoint_left.2 fun a ha hb ↦ lt_asymm ha.2.2 hb.2.1
  have hsub : (Λ ∩ Ioo x (r + x)) ∪ (Λ ∩ Ioo (r + x) (s + (r + x))) ⊆
      Λ ∩ Ioo x (r + s + x) := by
    rintro a (⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩)
    · exact ⟨ha, h1, by linarith⟩
    · exact ⟨ha, by linarith, by linarith⟩
  have h := encard_le_encard hsub
  rw [encard_union_eq hd] at h
  calc minCount Λ r + minCount Λ s
      ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)
        + ((Λ ∩ Ioo (r + x) (s + (r + x))).encard : ℝ≥0∞) :=
        add_le_add (iInf_le _ x) (iInf_le _ (r + x))
    _ ≤ _ := by exact_mod_cast h

/-- An interval of length `k r` contains `k` disjoint intervals of length `r`. -/
private theorem natCast_mul_minCount_le (hr : 0 ≤ r) (k : ℕ) :
    (k : ℝ≥0∞) * minCount Λ r ≤ minCount Λ (k * r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := minCount_add_le (Λ := Λ) (show 0 ≤ (k : ℝ) * r by positivity) hr
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (add_le_add ih le_rfl).trans h

/-- `maxCount` is subadditive in the length, up to the common end point of two intervals. -/
private theorem maxCount_add_le {s : ℝ} :
    maxCount Λ (r + s) ≤ maxCount Λ r + maxCount Λ s + 1 := by
  refine iSup_le fun x ↦ ?_
  have hsub : Λ ∩ Ioo x (r + s + x) ⊆
      insert (r + x) ((Λ ∩ Ioo x (r + x)) ∪ (Λ ∩ Ioo (r + x) (s + (r + x)))) := by
    rintro a ⟨ha, h1, h2⟩
    rcases lt_trichotomy a (r + x) with h | h | h
    · exact Or.inr (Or.inl ⟨ha, h1, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨ha, h, by linarith⟩)
  have h := (encard_le_encard hsub).trans ((encard_insert_le _ _).trans
    (add_le_add (encard_union_le _ _) le_rfl))
  calc ((Λ ∩ Ioo x (r + s + x)).encard : ℝ≥0∞)
      ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)
        + ((Λ ∩ Ioo (r + x) (s + (r + x))).encard : ℝ≥0∞) + 1 := by exact_mod_cast h
    _ ≤ _ := add_le_add (add_le_add
        (le_iSup (fun y ↦ ((Λ ∩ Ioo y (r + y)).encard : ℝ≥0∞)) x)
        (le_iSup (fun y ↦ ((Λ ∩ Ioo y (s + y)).encard : ℝ≥0∞)) (r + x))) le_rfl

/-- An interval of length `k r` is covered by `k` intervals of length `r` and their end points. -/
private theorem maxCount_natCast_mul_le (k : ℕ) :
    maxCount Λ (k * r) ≤ k * (maxCount Λ r + 1) := by
  induction k with
  | zero => simp [maxCount]
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    refine maxCount_add_le.trans ?_
    rw [add_assoc]
    exact add_le_add ih le_rfl

/-- The infimum in `lowerCount` is a minimum. -/
theorem exists_eq_lowerCount (Λ : Set ℝ) (r : ℝ) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = lowerCount Λ r := by
  obtain ⟨x, hx⟩ := ciInf_mem fun x : ℝ ↦ (Λ ∩ Ioo x (r + x)).encard
  refine ⟨x, le_antisymm (le_iInf fun y ↦ ENNReal.div_le_div_right ?_ _) (iInf_le _ x)⟩
  exact ENat.toENNReal_le.2 (hx.le.trans (iInf_le _ y))

/-- For a separated sequence the supremum in `upperCount` is a maximum. -/
theorem exists_eq_upperCount (hΛ : IsSeparatedReal Λ) (r : ℝ) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = upperCount Λ r := by
  obtain ⟨δ, hδ, hs⟩ := hΛ
  set f : ℝ → ℕ∞ := fun x ↦ (Λ ∩ Ioo x (r + x)).encard
  have hfin : (range f).Finite := by
    refine ((finite_Iic (⌊r / δ⌋₊ + 1)).image (Nat.cast : ℕ → ℕ∞)).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.1
      ((encard_le_encard (inter_subset_inter_right Λ Ioo_subset_Icc_self)).trans
        (encard_inter_Icc_le_of_separated hδ hs x r))
    exact ⟨n, hle, hn.symm⟩
  obtain ⟨x, hx⟩ := (range_nonempty f).csSup_mem hfin
  refine ⟨x, le_antisymm (le_iSup (fun y ↦ (f y : ℝ≥0∞) / ENNReal.ofReal r) x)
    (iSup_le fun y ↦ ENNReal.div_le_div_right ?_ _)⟩
  exact ENat.toENNReal_le.2 ((le_sSup (mem_range_self y)).trans hx.ge)

/-- The limit in the definition of `D⁻_BN` exists. -/
theorem tendsto_lowerCount (Λ : Set ℝ) :
    Tendsto (lowerCount Λ) atTop (𝓝 (bnLowerDensity Λ)) := by
  have key : ∀ r₀ : ℝ, 0 < r₀ → lowerCount Λ r₀ ≤ liminf (lowerCount Λ) atTop := by
    intro r₀ hr₀
    have hk : Tendsto (fun r : ℝ ↦ ⌊r / r₀⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hr₀)
    have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((⌊r / r₀⌋₊ : ℝ) / (⌊r / r₀⌋₊ + 1))
        * lowerCount Λ r₀) atTop (𝓝 (1 * lowerCount Λ r₀)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inl one_ne_zero)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.tendsto_ofReal ((tendsto_natCast_div_add_atTop (1 : ℝ)).comp hk)
    rw [one_mul] at h1
    rw [← h1.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop r₀] with r hr
    have hr0 : 0 < r := hr₀.trans_le hr
    set k := ⌊r / r₀⌋₊ with hk_def
    have hkr : (k : ℝ) * r₀ ≤ r := by
      have := Nat.floor_le (div_nonneg hr0.le hr₀.le)
      rwa [← hk_def, le_div_iff₀ hr₀] at this
    have hrk : r ≤ (k + 1) * r₀ := by
      have := Nat.lt_floor_add_one (r / r₀)
      rw [← hk_def, div_lt_iff₀ hr₀] at this
      exact this.le
    have hm : (k : ℝ≥0∞) * minCount Λ r₀ ≤ minCount Λ r :=
      (natCast_mul_minCount_le hr₀.le k).trans (minCount_mono hkr)
    rw [lowerCount_eq hr₀, lowerCount_eq hr0]
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    calc ENNReal.ofReal ((k : ℝ) / (k + 1)) * (minCount Λ r₀ / ENNReal.ofReal r₀)
        = (k : ℝ≥0∞) * minCount Λ r₀ / ENNReal.ofReal ((k + 1) * r₀) := by
          rw [ENNReal.ofReal_div_of_pos hk1, ENNReal.ofReal_natCast, ENNReal.ofReal_mul hk1.le,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
          ring
      _ ≤ minCount Λ r / ENNReal.ofReal r :=
          ENNReal.div_le_div hm (ENNReal.ofReal_le_ofReal hrk)
  refine tendsto_of_le_liminf_of_limsup_le le_rfl ?_
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  exact key r hr

/-- The limit in the definition of `D⁺_BN` exists. -/
theorem tendsto_upperCount (Λ : Set ℝ) :
    Tendsto (upperCount Λ) atTop (𝓝 (bnUpperDensity Λ)) := by
  have key : ∀ r₀ : ℝ, 0 < r₀ →
      limsup (upperCount Λ) atTop ≤ upperCount Λ r₀ + ENNReal.ofReal r₀⁻¹ := by
    intro r₀ hr₀
    have h0 : ENNReal.ofReal r₀⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hr₀)).ne'
    have h1 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r₀⁻¹ + r⁻¹) * (maxCount Λ r₀ + 1)) atTop
        (𝓝 (ENNReal.ofReal r₀⁻¹ * (maxCount Λ r₀ + 1))) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inl h0)
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add r₀⁻¹
    have h2 : ENNReal.ofReal r₀⁻¹ * (maxCount Λ r₀ + 1)
        = upperCount Λ r₀ + ENNReal.ofReal r₀⁻¹ := by
      rw [upperCount_eq, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hr₀, mul_add, mul_one]
    rw [← h2, ← h1.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    set k := ⌈r / r₀⌉₊ with hk_def
    have hkr : r ≤ (k : ℝ) * r₀ := by
      have := Nat.le_ceil (r / r₀)
      rwa [← hk_def, div_le_iff₀ hr₀] at this
    have hk : (k : ℝ) ≤ r / r₀ + 1 := (Nat.ceil_lt_add_one (div_nonneg hr.le hr₀.le)).le
    have hM : maxCount Λ r ≤ k * (maxCount Λ r₀ + 1) :=
      (maxCount_mono hkr).trans (maxCount_natCast_mul_le k)
    have hkr' : (k : ℝ≥0∞) / ENNReal.ofReal r ≤ ENNReal.ofReal (r₀⁻¹ + r⁻¹) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hr]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hr]
      refine hk.trans_eq ?_
      field_simp
    rw [upperCount_eq]
    refine (ENNReal.div_le_div_right hM _).trans ?_
    rw [ENNReal.mul_div_right_comm]
    exact mul_le_mul' hkr' le_rfl
  refine tendsto_of_le_liminf_of_limsup_le ?_ le_rfl
  have h3 : ∀ s : ℝ, 0 < s →
      limsup (upperCount Λ) atTop ≤ liminf (upperCount Λ) atTop + ENNReal.ofReal s⁻¹ := by
    intro s hs
    rw [← tsub_le_iff_right]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop s] with r hr
    rw [tsub_le_iff_right]
    refine (key r (hs.trans_le hr)).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact inv_anti₀ hs hr
  have h4 : Tendsto (fun s : ℝ ↦ liminf (upperCount Λ) atTop + ENNReal.ofReal s⁻¹) atTop
      (𝓝 (liminf (upperCount Λ) atTop + 0)) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.tendsto_ofReal tendsto_inv_atTop_zero).const_add _
  rw [add_zero] at h4
  refine ge_of_tendsto h4 ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact h3 s hs

/-- `D⁻_BN(Λ) ≤ D⁺_BN(Λ)`. -/
theorem bnLowerDensity_le_bnUpperDensity (Λ : Set ℝ) : bnLowerDensity Λ ≤ bnUpperDensity Λ := by
  refine (liminf_le_liminf (.of_forall fun r ↦ ?_)).trans liminf_le_limsup
  exact iInf_le_iSup

/-- A perturbation of order `1 / r` of a density disappears in the limit. -/
theorem tendsto_ofReal_add_mul_inv (D C : ℝ) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (D + C * r⁻¹)) atTop (𝓝 (ENNReal.ofReal D)) := by
  refine ENNReal.tendsto_ofReal ?_
  simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul C).const_add D

/-- An upper bound for the counts gives an upper bound for `D⁺_BN`. -/
theorem bnUpperDensity_le_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (D * r + C)) :
    bnUpperDensity Λ ≤ ENNReal.ofReal D := by
  rw [← (tendsto_ofReal_add_mul_inv D C).limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine iSup_le fun x ↦ (ENNReal.div_le_div_right (h x r hr) _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos hr]
  congr 1
  field_simp

/-- A lower bound for the counts gives a lower bound for `D⁻_BN`. -/
theorem le_bnLowerDensity_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ENNReal.ofReal (D * r - C) ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)) :
    ENNReal.ofReal D ≤ bnLowerDensity Λ := by
  rw [← (tendsto_ofReal_add_mul_inv D (-C)).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine le_iInf fun x ↦ le_of_eq_of_le ?_ (ENNReal.div_le_div_right (h x r hr) _)
  rw [← ENNReal.ofReal_div_of_pos hr]
  congr 1
  field_simp
  ring

/-- The upper density of a separated sequence is finite. -/
theorem bnUpperDensity_lt_top (hΛ : IsSeparatedReal Λ) : bnUpperDensity Λ < ∞ := by
  obtain ⟨δ, hδ, hs⟩ := hΛ
  refine (bnUpperDensity_le_of_forall (D := δ⁻¹) (C := 1) fun x r hr ↦ ?_).trans_lt
    ENNReal.ofReal_lt_top
  have h := (encard_le_encard (inter_subset_inter_right Λ Ioo_subset_Icc_self)).trans
    (encard_inter_Icc_le_of_separated hδ hs x r)
  refine (ENat.toENNReal_le.2 h).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Nat.cast_add_one, inv_mul_eq_div]
  gcongr
  exact Nat.floor_le (div_nonneg hr.le hδ.le)

/-- One more point does not change the upper density. -/
theorem bnUpperDensity_insert_le (Λ : Set ℝ) (x : ℝ) :
    bnUpperDensity (insert x Λ) ≤ bnUpperDensity Λ := by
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
    simpa using ENNReal.tendsto_ofReal_atTop.inv
  have h3 := (tendsto_upperCount Λ).add h2
  rw [add_zero] at h3
  exact (limsup_le_limsup (.of_forall hcnt)).trans_eq h3.limsup_eq

/-- The points `k / D` of the lattice are distinct. -/
theorem injective_intCast_div (hD : 0 < D) : Function.Injective fun k : ℤ ↦ (k : ℝ) / D :=
  fun _ _ hab ↦ Int.cast_injective ((div_left_inj₀ hD.ne').1 hab)

/-- The number of points of the lattice `ℤ / D` in an interval. -/
theorem abs_ncard_lattice_sub_le (hD : 0 < D) (hr : 0 < r) (x : ℝ) :
    |((range fun k : ℤ ↦ (k : ℝ) / D) ∩ Ioo x (r + x)).ncard - D * r| ≤ 1 := by
  have hset : (range fun k : ℤ ↦ (k : ℝ) / D) ∩ Ioo x (r + x)
      = (fun k : ℤ ↦ (k : ℝ) / D) '' (Finset.Ioo ⌊D * x⌋ ⌈D * (r + x)⌉ : Set ℤ) := by
    rw [inter_comm, ← image_preimage_eq_inter_range]
    congr 1
    ext k
    simp only [mem_preimage, mem_Ioo, Finset.coe_Ioo, Int.floor_lt, Int.lt_ceil,
      lt_div_iff₀ hD, div_lt_iff₀ hD, mul_comm D]
  rw [hset, ncard_image_of_injective _ (injective_intCast_div hD), ncard_coe_finset, Int.card_Ioo]
  have h1 := Int.floor_le (D * x)
  have h2 := Int.sub_one_lt_floor (D * x)
  have h3 := Int.le_ceil (D * (r + x))
  have h4 := Int.ceil_lt_add_one (D * (r + x))
  have h5 : D * (r + x) = D * r + D * x := by ring
  have h6 : 0 < D * r := mul_pos hD hr
  have h7 : ⌊D * x⌋ < ⌈D * (r + x)⌉ := by
    have : (⌊D * x⌋ : ℝ) < ⌈D * (r + x)⌉ := by linarith [h5]
    exact_mod_cast this
  have h8 : (((⌈D * (r + x)⌉ - ⌊D * x⌋ - 1).toNat : ℕ) : ℝ)
      = (⌈D * (r + x)⌉ : ℝ) - ⌊D * x⌋ - 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by lia)]
    push_cast
    ring
  rw [h8, abs_le]
  constructor <;> linarith [h5]

/-- The indices of the points of the lattice `ℤ / D` in an interval, as a finite set. -/
theorem exists_finset_lattice_Ioo (hD : 0 < D) (hr : 0 < r) (x : ℝ) :
    ∃ J : Finset ℤ, (∀ k : ℤ, k ∈ J ↔ (k : ℝ) / D ∈ Ioo x (r + x)) ∧
      |(J.card : ℝ) - D * r| ≤ 1 := by
  have hfin : {k : ℤ | (k : ℝ) / D ∈ Ioo x (r + x)}.Finite := by
    refine (finite_Ioo ⌊D * x⌋ ⌈D * (r + x)⌉).subset fun k hk ↦ ?_
    exact ⟨Int.floor_lt.2 ((lt_div_iff₀' hD).1 hk.1), Int.lt_ceil.2 ((div_lt_iff₀' hD).1 hk.2)⟩
  refine ⟨hfin.toFinset, fun k ↦ hfin.mem_toFinset, ?_⟩
  have h := abs_ncard_lattice_sub_le hD hr x
  rw [inter_comm, ← image_preimage_eq_inter_range,
    ncard_image_of_injective _ (injective_intCast_div hD)] at h
  rwa [← ncard_eq_toFinset_card _ hfin]

/-- The lattice `ℤ / D` is separated. -/
theorem isSeparatedReal_lattice (hD : 0 < D) :
    IsSeparatedReal (range fun k : ℤ ↦ (k : ℝ) / D) := by
  refine ⟨D⁻¹, inv_pos.2 hD, ?_⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hne
  have hkl : k ≠ l := fun h ↦ hne (by rw [h])
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hkl)
  rw [← sub_div, abs_div, abs_of_pos hD, inv_eq_one_div]
  exact div_le_div_of_nonneg_right h1 hD.le

/-- The lattice `ℤ / D` has density `D`. -/
theorem bnDensity_lattice (hD : 0 < D) :
    bnLowerDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D ∧
      bnUpperDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D := by
  set Λ := range fun k : ℤ ↦ (k : ℝ) / D with hΛ
  have hcount : ∀ x r : ℝ, 0 < r →
      ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (D * r + 1) ∧
        ENNReal.ofReal (D * r - 1) ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) := by
    intro x r hr
    have hfin : (Λ ∩ Ioo x (r + x)).Finite :=
      ((isSeparatedReal_lattice hD).finite_inter_Icc _ _).subset
        (inter_subset_inter_right Λ Ioo_subset_Icc_self)
    have h := abs_le.1 (abs_ncard_lattice_sub_le hD hr x)
    rw [← hΛ] at h
    rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [h.2]),
      ENNReal.ofReal_le_ofReal (by linarith [h.1])⟩
  have hu : bnUpperDensity Λ ≤ ENNReal.ofReal D :=
    bnUpperDensity_le_of_forall fun x r hr ↦ (hcount x r hr).1
  have hl : ENNReal.ofReal D ≤ bnLowerDensity Λ :=
    le_bnLowerDensity_of_forall fun x r hr ↦ (hcount x r hr).2
  have h := bnLowerDensity_le_bnUpperDensity Λ
  exact ⟨le_antisymm (h.trans hu) hl, le_antisymm hu (hl.trans h)⟩

/-- There are arbitrarily large numbers of the form `M / D`. -/
private theorem exists_pos_nat_le_div (hD : 0 < D) (x : ℝ) : ∃ M : ℕ, 0 < M ∧ x ≤ M / D := by
  obtain ⟨M, hM⟩ := exists_nat_ge (D * x)
  refine ⟨M + 1, Nat.succ_pos _, ?_⟩
  rw [le_div_iff₀' hD, Nat.cast_add_one]
  linarith

/-- A finite set of at most `M` reals is covered by `M` values, the other ones being `p`. -/
private theorem exists_fill {A : Finset ℝ} {M : ℕ} (hA : A.card ≤ M) (p : ℝ) :
    ∃ σ : ℕ → ℝ, (∀ a ∈ A, ∃ i < M, σ i = a) ∧ ∀ i, σ i ∈ A ∨ σ i = p := by
  refine ⟨fun i ↦ A.toList.getD i p, fun a ha ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi, h⟩ := List.getElem_of_mem (Finset.mem_toList.2 ha)
    refine ⟨i, lt_of_lt_of_le (by simpa using hi) hA, ?_⟩
    dsimp only
    rw [List.getD_eq_getElem _ _ hi, h]
  · dsimp only
    by_cases hi : i < A.toList.length
    · left
      rw [List.getD_eq_getElem _ _ hi, ← Finset.mem_toList]
      exact List.getElem_mem hi
    · right
      exact List.getD_eq_default _ _ (not_lt.1 hi)

/-- As `exists_fill`, with the value `0` taken at the index `0` and nowhere else. -/
private theorem exists_fill_zero {A : Finset ℝ} {M : ℕ} (hA : A.card ≤ M) (h0 : (0 : ℝ) ∈ A)
    (p : ℝ) : ∃ σ : ℕ → ℝ, σ 0 = 0 ∧ (∀ a ∈ A, a ≠ 0 → ∃ i < M, σ i = a) ∧
      ∀ i, i ≠ 0 → (σ i ∈ A ∧ σ i ≠ 0) ∨ σ i = p := by
  have hcard : (A.erase 0).card ≤ M - 1 := by
    rw [Finset.card_erase_of_mem h0]; lia
  obtain ⟨σ, h1, h2⟩ := exists_fill hcard p
  refine ⟨fun i ↦ if i = 0 then 0 else σ (i - 1), ite_eq_left rfl, fun a ha ha0 ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨i, hi, h⟩ := h1 a (Finset.mem_erase.2 ⟨ha0, ha⟩)
    refine ⟨i + 1, by lia, ?_⟩
    simpa using h
  · rcases h2 (i - 1) with h | h
    · rw [Finset.mem_erase] at h
      exact Or.inl (by simpa only [ite_eq_right hi] using ⟨h.2, h.1⟩)
    · exact Or.inr (by simpa only [ite_eq_right hi] using h)

/-- The position of `k / D` when `k` is divided by `M`. -/
private theorem intCast_div_mem (hD : 0 < D) {M : ℕ} (hM : 0 < M) (k : ℤ) :
    (k : ℝ) / D ∈ Ico (((k / M : ℤ) : ℝ) * (M / D)) (((k / M : ℤ) : ℝ) * (M / D) + M / D) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_nonneg k hM'.ne'
  have h2 := Int.emod_lt_of_pos k hM'
  have h3 := Int.mul_ediv_add_emod k M
  have h4 : (M : ℤ) * (k / M) ≤ k := by lia
  have h5 : k < (M : ℤ) * (k / M) + M := by lia
  have h4' : (M : ℝ) * ((k / M : ℤ) : ℝ) ≤ k := by exact_mod_cast h4
  have h5' : (k : ℝ) < (M : ℝ) * ((k / M : ℤ) : ℝ) + M := by exact_mod_cast h5
  have e : ((k / M : ℤ) : ℝ) * (M / D) = (M : ℝ) * ((k / M : ℤ) : ℝ) / D := by ring
  rw [e, ← add_div]
  exact ⟨div_le_div_of_nonneg_right h4' hD.le, div_lt_div_of_pos_right h5' hD⟩

/-- If `D⁺_BN(Λ) < D`, there is `M` such that the intervals of length `M / D` contain at most `M`
points. -/
private theorem exists_forall_encard_Ico_le (h : bnUpperDensity Λ < ENNReal.ofReal D) :
    ∃ M : ℕ, 0 < M ∧ ∀ c : ℝ, (Λ ∩ Ico c (M / D + c)).encard ≤ M := by
  have hD : 0 < D := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  obtain ⟨E, h1, h2⟩ := exists_between h
  have hE : E ≠ ∞ := (h2.trans ENNReal.ofReal_lt_top).ne
  set d := E.toReal with hd
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdD : d < D := (ENNReal.lt_ofReal_iff_toReal_lt hE).1 h2
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt h1)
  obtain ⟨M, hM, hMr⟩ := exists_pos_nat_le_div hD (max r₀ (D - d)⁻¹)
  refine ⟨M, hM, fun c ↦ ?_⟩
  set r : ℝ := M / D with hr
  have hr0 : 0 < r := by positivity
  have hDr : D * r = M := by rw [hr]; field_simp
  have h3 : ((Λ ∩ Ioo c (r + c)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (d * r) := by
    have h4 := (le_iSup (fun y ↦ ((Λ ∩ Ioo y (r + y)).encard : ℝ≥0∞)
      / ENNReal.ofReal r) c).trans (hr₀ r ((le_max_left _ _).trans hMr)).le
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top] at h4
    rwa [ENNReal.ofReal_mul hd0, hd, ENNReal.ofReal_toReal hE]
  have hsub : Λ ∩ Ico c (r + c) ⊆ insert c (Λ ∩ Ioo c (r + c)) := by
    rintro a ⟨ha, hac, har⟩
    exact hac.eq_or_lt.imp Eq.symm fun h ↦ ⟨ha, h, har⟩
  have h5 : d * r + 1 ≤ M := by
    have h6 : (D - d)⁻¹ ≤ r := (le_max_right _ _).trans hMr
    rw [inv_le_iff_one_le_mul₀ (sub_pos.2 hdD)] at h6
    linarith
  refine ENat.toENNReal_le.1
    ((ENat.toENNReal_le.2 ((encard_le_encard hsub).trans (encard_insert_le _ _))).trans ?_)
  rw [ENat.toENNReal_add, ENat.toENNReal_one, ENat.toENNReal_coe]
  refine (add_le_add h3 le_rfl).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h5

/-- The points of `Λ - b` in the cell `[j r, (j + 1) r)`, listed as the values of a function on
`{0, …, M - 1}`; the other values are the middle point of the cell. For `j = 0` the point `0` has
the index `0`. -/
private theorem exists_fill_cell {b : ℝ} (hb : b ∈ Λ) {M : ℕ} (hr : 0 < r)
    (hcount : ∀ c : ℝ, (Λ ∩ Ico c (r + c)).encard ≤ M) (j : ℤ) :
    ∃ σ : ℕ → ℝ, (j = 0 → σ 0 = 0) ∧
      (∀ t, t + b ∈ Λ → t ∈ Ico (j * r) (j * r + r) → t ≠ 0 → ∃ i < M, σ i = t) ∧
      ∀ i : ℕ, (j = 0 → i ≠ 0) →
        (σ i + b ∈ Λ ∧ σ i ∈ Ico (j * r) (j * r + r) ∧ σ i ≠ 0) ∨ σ i = j * r + r / 2 := by
  have hA := encard_le_coe_iff_finite_ncard_le.1 <|
    (encard_le_encard_of_injOn (s := {t : ℝ | t + b ∈ Λ ∧ t ∈ Ico (j * r) (j * r + r)})
      (t := Λ ∩ Ico (j * r + b) (r + (j * r + b))) (f := fun t ↦ t + b)
      (fun t ht ↦ ⟨ht.1, by linarith [ht.2.1], by linarith [ht.2.2]⟩)
      (add_left_injective b).injOn).trans (hcount (j * r + b))
  obtain ⟨A, hAm, hAc⟩ : ∃ A : Finset ℝ,
      (∀ t, t ∈ A ↔ t + b ∈ Λ ∧ t ∈ Ico (j * r) (j * r + r)) ∧ A.card ≤ M :=
    ⟨hA.1.toFinset, fun t ↦ hA.1.mem_toFinset, by rw [← ncard_eq_toFinset_card _ hA.1]; exact hA.2⟩
  by_cases hj : j = 0
  · subst hj
    obtain ⟨σ, h1, h2, h3⟩ := exists_fill_zero hAc ((hAm 0).2 ⟨by simpa using hb, by simp [hr]⟩)
      (((0 : ℤ) : ℝ) * r + r / 2)
    exact ⟨σ, fun _ ↦ h1, fun t h4 h5 ↦ h2 t ((hAm t).2 ⟨h4, h5⟩),
      fun i hi ↦ (h3 i (hi rfl)).imp_left fun h ↦ and_assoc.1 ⟨(hAm _).1 h.1, h.2⟩⟩
  · obtain ⟨σ, h1, h2⟩ := exists_fill hAc (j * r + r / 2)
    refine ⟨σ, fun h ↦ absurd h hj, fun t h4 h5 _ ↦ h1 t ((hAm t).2 ⟨h4, h5⟩), fun i _ ↦
      (h2 i).imp_left fun h ↦ and_assoc.1 ⟨(hAm _).1 h, fun h0 ↦ hj ?_⟩⟩
    have h' := ((hAm _).1 h).2
    rw [h0] at h'
    have h3 : (j : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [Int.cast_one]
      exact lt_of_mul_lt_mul_right (by linarith [h'.1]) hr.le
    have h4 : ((-1 : ℤ) : ℝ) < (j : ℝ) := by
      have : (-1) * r < (j : ℝ) * r := by linarith [h'.2]
      simpa using lt_of_mul_lt_mul_right this hr.le
    rw [Int.cast_lt] at h3 h4
    lia

/-- If `D⁺_BN(Λ) < D`, then, seen from each of its points `b`, the sequence is contained in a
sequence `γ` at bounded distance from the lattice `ℤ / D`, with `γ 0 = 0` and no other point near
`0`. -/
theorem exists_enumeration_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal D) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ b ∈ Λ, ∃ γ : ℤ → ℝ, γ 0 = 0 ∧ (∀ k, |γ k - k / D| ≤ L) ∧
      (∀ k, k ≠ 0 → δ ≤ |γ k|) ∧ ∀ a ∈ Λ, a ≠ b → ∃ k, k ≠ 0 ∧ γ k = a - b := by
  have hD : 0 < D := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  obtain ⟨M, hM, hcount⟩ := exists_forall_encard_Ico_le h
  set r : ℝ := M / D with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨δ, hδ, hs⟩ := hΛ
  refine ⟨r, min (r / 2) δ, hr0.le, lt_min (half_pos hr0) hδ, fun b hb ↦ ?_⟩
  choose σ hσ0 hσA hσv using exists_fill_cell hb hr0 hcount
  set γ : ℤ → ℝ := fun k ↦ σ (k / M) (k % M).toNat with hγ
  have hγ0 : γ 0 = 0 := by simpa [hγ] using hσ0 0 rfl
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hidx : ∀ k : ℤ, k ≠ 0 → k / (M : ℤ) = 0 → (k % (M : ℤ)).toNat ≠ 0 := by
    intro k hk hq h
    have h1 := Int.emod_nonneg k hM'.ne'
    have h2 := Int.mul_ediv_add_emod k M
    rw [hq, mul_zero, zero_add] at h2
    lia
  have hγv : ∀ k : ℤ, k ≠ 0 → (γ k + b ∈ Λ ∧
      γ k ∈ Ico (((k / M : ℤ) : ℝ) * r) (((k / M : ℤ) : ℝ) * r + r) ∧ γ k ≠ 0) ∨
      γ k = ((k / M : ℤ) : ℝ) * r + r / 2 := fun k hk ↦ hσv _ _ (hidx k hk)
  refine ⟨γ, hγ0, fun k ↦ ?_, fun k hk ↦ ?_, fun a ha hab ↦ ?_⟩
  · have h1 := intCast_div_mem hD hM k
    rw [← hr] at h1
    have h2 : γ k ∈ Icc (((k / M : ℤ) : ℝ) * r) (((k / M : ℤ) : ℝ) * r + r) := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hγ0]; simp [hr0.le]
      rcases hγv k hk with h | h
      · exact Ico_subset_Icc_self h.2.1
      · rw [h]; constructor <;> linarith
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rcases hγv k hk with ⟨h, -, h0⟩ | h
    · refine (min_le_right _ _).trans ?_
      have h1 := hs _ h b hb (by simpa using h0)
      simpa using h1
    · refine (min_le_left _ _).trans ?_
      have h1 : (1 / 2 : ℝ) ≤ |((k / M : ℤ) : ℝ) + 1 / 2| := by
        rcases le_or_gt 0 (k / (M : ℤ)) with hq | hq
        · have : (0 : ℝ) ≤ ((k / M : ℤ) : ℝ) := by exact_mod_cast hq
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : ((k / M : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hq
          rw [abs_of_nonpos (by linarith)]; linarith
      have h2 : ((k / M : ℤ) : ℝ) * r + r / 2 = (((k / M : ℤ) : ℝ) + 1 / 2) * r := by ring
      rw [h, h2, abs_mul, abs_of_pos hr0]
      have h3 := mul_le_mul_of_nonneg_right h1 hr0.le
      linarith
  · set t := a - b with ht
    have ht0 : t ≠ 0 := sub_ne_zero.2 hab
    set j : ℤ := ⌊t / r⌋ with hj
    have htj : t < j * r + r := by
      have := (div_lt_iff₀ hr0).1 (Int.lt_floor_add_one (t / r))
      rw [← hj] at this
      linarith
    obtain ⟨i, hiM, hi⟩ := hσA j t (by simpa [ht] using ha)
      ⟨(le_div_iff₀ hr0).1 (Int.floor_le _), htj⟩ ht0
    have hiM' : (i : ℤ) < M := by exact_mod_cast hiM
    have hq : ((i : ℤ) + M * j) / M = j := by
      rw [Int.add_mul_ediv_left _ _ hM'.ne', Int.ediv_eq_zero_of_lt (by positivity) hiM',
        zero_add]
    have hm : ((i : ℤ) + M * j) % M = i := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hiM']
    have hk : γ ((i : ℤ) + M * j) = t := by
      simp only [hγ, hq, hm, Int.toNat_natCast, hi]
    refine ⟨(i : ℤ) + M * j, fun h0 ↦ ht0 ?_, hk⟩
    rw [← hk, h0, hγ0]

/-- If `D < D⁻_BN(Λ)`, then, seen from any point `x`, the sequence contains a sequence `γ` at
bounded distance from the lattice `ℤ / D`. -/
theorem exists_enumeration_of_lt_bnLowerDensity (hD : 0 < D)
    (h : ENNReal.ofReal D < bnLowerDensity Λ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, ∃ γ : ℤ → ℝ, Function.Injective γ ∧ (∀ k, x + γ k ∈ Λ) ∧
      ∀ k, |γ k - k / D| ≤ L := by
  obtain ⟨E, h1, h2⟩ := exists_between h
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf h2)
  obtain ⟨M, hM, hMr⟩ := exists_pos_nat_le_div hD r₀
  set r : ℝ := M / D with hr
  have hr0 : 0 < r := by positivity
  have hDr : D * r = M := by rw [hr]; field_simp
  have hcount : ∀ c : ℝ, (M : ℕ∞) ≤ (Λ ∩ Ioo c (r + c)).encard := by
    intro c
    have h3 := hr₀ r hMr
    have h4 : ENNReal.ofReal D ≤ ((Λ ∩ Ioo c (r + c)).encard : ℝ≥0∞) / ENNReal.ofReal r :=
      h1.le.trans (h3.le.trans (iInf_le _ c))
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr0).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hD.le, hDr,
      ENNReal.ofReal_natCast] at h4
    exact ENat.toENNReal_le.1 (by simpa using h4)
  refine ⟨r, hr0.le, fun x ↦ ?_⟩
  have hσ : ∀ j : ℤ, ∃ σ : Fin M → ℝ, Function.Injective σ ∧
      ∀ i, x + σ i ∈ Λ ∧ σ i ∈ Ioo (j * r) (j * r + r) := by
    intro j
    obtain ⟨t, ht, htM⟩ := exists_subset_encard_eq (hcount (j * r + x))
    have htfin : t.Finite := finite_of_encard_eq_coe htM
    have hcard : htfin.toFinset.card = M := by
      rw [← ncard_eq_toFinset_card _ htfin, ncard_def, htM, ENat.toNat_natCast]
    set e := htfin.toFinset.equivFinOfCardEq hcard
    refine ⟨fun i ↦ (e.symm i : ℝ) - x, fun i i' hii ↦ ?_, fun i ↦ ?_⟩
    · exact e.symm.injective (Subtype.ext (sub_left_injective hii))
    · have hm := ht (htfin.mem_toFinset.1 (e.symm i).property)
      refine ⟨by simpa using hm.1, ?_, ?_⟩
      · linarith [hm.2.1]
      · linarith [hm.2.2]
  choose σ hinj hσ using hσ
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hlt : ∀ k : ℤ, (k % (M : ℤ)).toNat < M := fun k ↦ by
    have := Int.emod_nonneg k hM'.ne'
    have := Int.emod_lt_of_pos k hM'
    lia
  set γ : ℤ → ℝ := fun k ↦ σ (k / M) ⟨(k % M).toNat, hlt k⟩
  refine ⟨γ, fun k k' hk ↦ ?_, fun k ↦ (hσ _ _).1, fun k ↦ ?_⟩
  · have m1 : γ k ∈ Ioo (((k / M : ℤ) : ℝ) * r) (((k / M : ℤ) : ℝ) * r + r) := (hσ _ _).2
    have m2 : γ k' ∈ Ioo (((k' / M : ℤ) : ℝ) * r) (((k' / M : ℤ) : ℝ) * r + r) := (hσ _ _).2
    rw [← hk] at m2
    have hlt' : ∀ a b : ℤ, (a : ℝ) * r < b * r + r → a ≤ b := fun a b hab ↦ by
      have : (a : ℝ) * r < ((b + 1 : ℤ) : ℝ) * r := by push_cast; linarith
      have := Int.cast_lt.1 (lt_of_mul_lt_mul_right this hr0.le)
      lia
    have hq : k / (M : ℤ) = k' / M :=
      le_antisymm (hlt' _ _ (m1.1.trans m2.2)) (hlt' _ _ (m2.1.trans m1.2))
    have key : ∀ (j j' : ℤ) (i i' : Fin M), j = j' → σ j i = σ j' i' → i = i' := by
      rintro j _ i i' rfl h
      exact hinj j h
    have hm := Fin.val_eq_of_eq (key _ _ _ _ hq hk)
    have h6 := Int.emod_nonneg k hM'.ne'
    have h7 := Int.emod_nonneg k' hM'.ne'
    have h3 := Int.mul_ediv_add_emod k M
    have h4 := Int.mul_ediv_add_emod k' M
    have h5 : k % (M : ℤ) = k' % M := by
      simp only at hm
      lia
    rw [← h3, ← h4, hq, h5]
  · have h1 := intCast_div_mem hD hM k
    rw [← hr] at h1
    have h2 : γ k ∈ Ioo (((k / M : ℤ) : ℝ) * r) (((k / M : ℤ) : ℝ) * r + r) := (hσ _ _).2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DHM

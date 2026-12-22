/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs

/-!
# Separated sequences of real numbers

Elementary facts on `δ`-separated sets of real numbers that are used in the modules on the
Paley–Wiener space (M01, M03, M06, M08): they are countable and have finitely many points in
bounded intervals, one point can be added, and the intervals of length `δ` around the points are
disjoint.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace DHM

variable {Λ : Set ℝ} {δ : ℝ}

/-- In a `δ`-separated set, `a ↦ ⌊(a - c) / δ⌋` is injective. -/
theorem injOn_floor_of_separated (hδ : 0 < δ) (hs : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|)
    (c : ℝ) : InjOn (fun a : ℝ ↦ ⌊(a - c) / δ⌋) Λ := by
  intro a ha b hb hab
  by_contra hne
  have h := Int.abs_sub_lt_one_of_floor_eq_floor hab
  rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hδ, div_lt_one hδ] at h
  exact (hs a ha b hb hne).not_gt h

/-- A `δ`-separated set has at most `r / δ + 1` points in a closed interval of length `r`. -/
theorem encard_inter_Icc_le_of_separated (hδ : 0 < δ)
    (hs : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) (x r : ℝ) :
    (Λ ∩ Icc x (r + x)).encard ≤ ((⌊r / δ⌋₊ + 1 : ℕ) : ℕ∞) := by
  have hmaps : MapsTo (fun a ↦ ⌊(a - x) / δ⌋) (Λ ∩ Icc x (r + x)) (Finset.Icc 0 ⌊r / δ⌋) := by
    intro a ha
    rw [Finset.coe_Icc]
    refine ⟨Int.floor_nonneg.2 (div_nonneg (sub_nonneg.2 ha.2.1) hδ.le), Int.floor_le_floor ?_⟩
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.2 ha.2.2) hδ.le
  refine (encard_le_encard_of_injOn hmaps
    ((injOn_floor_of_separated hδ hs x).mono inter_subset_left)).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Int.card_Icc, sub_zero, ← Int.floor_toNat, Nat.cast_le,
    Int.toNat_le, Nat.cast_add_one]
  exact add_le_add (Int.self_le_toNat _) le_rfl

/-- A separated set has finitely many points in a bounded interval. -/
theorem IsSeparatedReal.finite_inter_Icc (hΛ : IsSeparatedReal Λ) (x y : ℝ) :
    (Λ ∩ Icc x y).Finite := by
  obtain ⟨δ, hδ, hs⟩ := hΛ
  have h := encard_inter_Icc_le_of_separated hδ hs x (y - x)
  rw [sub_add_cancel] at h
  exact finite_of_encard_le_coe h

/-- A separated set is countable. -/
theorem IsSeparatedReal.countable (hΛ : IsSeparatedReal Λ) : Λ.Countable := by
  obtain ⟨δ, hδ, hs⟩ := hΛ
  exact (mapsTo_univ _ Λ).countable_of_injOn (injOn_floor_of_separated hδ hs 0) countable_univ

/-- A separated set remains separated when a point is added. -/
theorem IsSeparatedReal.insert (hΛ : IsSeparatedReal Λ) (x : ℝ) :
    IsSeparatedReal (insert x Λ) := by
  obtain ⟨d, hd, hs⟩ := hΛ
  obtain ⟨d', hd', hx⟩ : ∃ d' : ℝ, 0 < d' ∧ ∀ a ∈ Λ, x ≠ a → d' ≤ |x - a| := by
    by_cases hnear : ∃ a ∈ Λ, x ≠ a ∧ |x - a| < d / 2
    · obtain ⟨a, ha, hne, hxa⟩ := hnear
      refine ⟨min (d / 2) |x - a|, lt_min (half_pos hd) (abs_pos.2 (sub_ne_zero.2 hne)),
        fun b hb _ ↦ ?_⟩
      rcases eq_or_ne a b with rfl | hab
      · exact min_le_right _ _
      · have h := abs_sub_le a x b
        rw [abs_sub_comm a x] at h
        linarith [min_le_left (d / 2) |x - a|, hs a ha b hb hab]
    · push Not at hnear
      exact ⟨d / 2, half_pos hd, hnear⟩
  refine ⟨min d d', lt_min hd hd', fun a ha b hb hab ↦ ?_⟩
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact (min_le_right _ _).trans (hx b hb hab)
  · rw [abs_sub_comm]
    exact (min_le_right _ _).trans (hx a ha hab.symm)
  · exact (min_le_left _ _).trans (hs a ha b hb hab)

/-- The intervals of length `δ` around the points of a `δ`-separated set, translated by `-c`, are
disjoint. -/
theorem pairwiseDisjoint_Ioo_of_separated (hs : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|) (c : ℝ) :
    Λ.PairwiseDisjoint fun a ↦ Ioo (a - c - δ / 2) (a - c + δ / 2) := by
  refine fun a ha b hb hab ↦ Set.disjoint_left.2 fun y hya hyb ↦ (hs a ha b hb hab).not_gt ?_
  exact abs_lt.2 ⟨by linarith [hya.2, hyb.1], by linarith [hya.1, hyb.2]⟩

/-- The integrals of a function `W` on disjoint intervals around the points of a `δ`-separated set,
translated by `-c`, add up to at most the integral of `W` on a set that contains the intervals. -/
theorem sum_setLIntegral_Ioo_le_of_separated (hs : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ |a - b|)
    (c : ℝ) (W : ℝ → ℝ≥0∞) {S : Set ℝ} (T : Finset Λ)
    (hT : ∀ a ∈ T, Ioo ((a : ℝ) - c - δ / 2) (a - c + δ / 2) ⊆ S) :
    ∑ a ∈ T, ∫⁻ y in Ioo ((a : ℝ) - c - δ / 2) (a - c + δ / 2), W y ≤ ∫⁻ y in S, W y := by
  have hdisj : (T : Set Λ).PairwiseDisjoint
      fun a : Λ ↦ Ioo ((a : ℝ) - c - δ / 2) (a - c + δ / 2) := fun a _ b _ hab ↦
    pairwiseDisjoint_Ioo_of_separated hs c a.property b.property (Subtype.coe_injective.ne hab)
  rw [← lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
  exact lintegral_mono_set (iUnion₂_subset hT)

end DHM

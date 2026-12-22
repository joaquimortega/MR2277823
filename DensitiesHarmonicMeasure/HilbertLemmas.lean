/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Lemmas on Hilbert spaces (M02)

A compactness lemma for interpolation problems, and the two comparison inequalities behind the
necessary density conditions (J. Ramanathan, T. Steger, *Incompleteness of sparse coherent states*,
Appl. Comput. Harmon. Anal. **2** (1995)), in the simple case of a comparison with an orthonormal
basis.
-/

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace

namespace DHM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι κ : Type*}

/-- Weak compactness of the balls of a Hilbert space, along an ultrafilter. -/
theorem exists_tendsto_inner [CompleteSpace H] (𝒰 : Ultrafilter ι) {ψ : ι → H} {C : ℝ}
    (h : ∀ i, ‖ψ i‖ ≤ C) :
    ∃ φ : H, ‖φ‖ ≤ C ∧ ∀ k : H, Tendsto (fun i ↦ ⟪k, ψ i⟫_ℂ) 𝒰 (𝓝 ⟪k, φ⟫_ℂ) := by
  let T : H → WeakDual ℂ H := fun x ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H x)
  obtain ⟨ℓ, hℓ, hlim⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := H) 0 C).ultrafilter_le_nhds
    (𝒰.map (fun i ↦ T (ψ i))) (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      refine Filter.univ_mem' fun i ↦ ?_
      simpa [T, mem_closedBall_zero_iff] using h i)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual ℓ), ?_, fun k ↦ ?_⟩
  · simpa using hℓ
  · have h1 : Tendsto (fun i ↦ T (ψ i) k) 𝒰 (𝓝 (ℓ k)) :=
      ((WeakDual.continuous_eval continuous_id k).tendsto ℓ).comp hlim
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    convert h2 using 2
    · simp [T, inner_conj_symm]
    · rw [← inner_conj_symm]; congr 1
      exact InnerProductSpace.toDual_symm_apply

/-- If the finite subproblems of `⟪k i, f⟫ = a i` have solutions with `‖f‖ ≤ C`, then so has the
whole problem. -/
theorem exists_forall_inner_eq [CompleteSpace H] (k : ι → H) (a : ι → ℂ) {C : ℝ}
    (h : ∀ S : Finset ι, ∃ f : H, ‖f‖ ≤ C ∧ ∀ i ∈ S, ⟪k i, f⟫_ℂ = a i) :
    ∃ f : H, ‖f‖ ≤ C ∧ ∀ i, ⟪k i, f⟫_ℂ = a i := by
  classical
  choose F hF hFa using h
  obtain ⟨φ, hφ, hl⟩ := exists_tendsto_inner (Ultrafilter.of (atTop : Filter (Finset ι))) hF
  refine ⟨φ, hφ, fun i ↦ tendsto_nhds_unique (hl (k i)) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ultrafilter.of_le _ (eventually_ge_atTop {i})] with S hS
  exact (hFa S i (hS (by simp))).symm

/-- Comparison for interpolation: if the `k i`, `i ∈ S`, have a biorthogonal system bounded by `C`
and are at distance at most `ε` from the span of the orthonormal vectors `e γ`, `γ ∈ J`, then
`#S (1 - C ε) ≤ #J`. -/
theorem card_mul_le_of_biorthogonal [DecidableEq ι] {e : κ → H} (he : Orthonormal ℂ e)
    {S : Finset ι} {J : Finset κ} {k F : ι → H} {C ε : ℝ} (hF : ∀ i ∈ S, ‖F i‖ ≤ C)
    (hkF : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, F j⟫_ℂ = if i = j then 1 else 0)
    (hε : ∀ i ∈ S, ‖k i - ∑ γ ∈ J, ⟪e γ, k i⟫_ℂ • e γ‖ ≤ ε) :
    (S.card : ℝ) * (1 - C * ε) ≤ J.card := by
  rcases S.eq_empty_or_nonempty with rfl | -
  · simp
  let V : Submodule ℂ H := Submodule.span ℂ (range fun i : S ↦ k i)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (finite_range _)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦ Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  let f : ι → H := fun j ↦ V.starProjection (F j)
  have hkg : ∀ i ∈ S, ∀ g : H, ⟪k i, V.starProjection g⟫_ℂ = ⟪k i, g⟫_ℂ := by
    intro i hi g
    rw [← V.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (hkV i hi)]
  have hfC : ∀ i ∈ S, ‖f i‖ ≤ C := fun i hi ↦
    (V.norm_starProjection_apply_le _).trans (hF i hi)
  have hkf : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, f j⟫_ℂ = if i = j then 1 else 0 := by
    intro i hi j hj
    rw [hkg i hi, hkF i hi j hj]
  have hP : ∀ g : H, V.starProjection g = ∑ i ∈ S, ⟪k i, g⟫_ℂ • f i := by
    intro g
    set d := V.starProjection g - ∑ i ∈ S, ⟪k i, g⟫_ℂ • f i with hd
    have hdV : d ∈ V := sub_mem (V.starProjection_apply_mem g)
      (sum_mem fun i _ ↦ V.smul_mem _ (V.starProjection_apply_mem _))
    have hdk : ∀ j ∈ S, ⟪k j, d⟫_ℂ = 0 := by
      intro j hj
      rw [hd, inner_sub_right, hkg j hj, inner_sum]
      have : ∑ i ∈ S, ⟪k j, ⟪k i, g⟫_ℂ • f i⟫_ℂ = ⟪k j, g⟫_ℂ := by
        rw [Finset.sum_eq_single_of_mem j hj]
        · rw [inner_smul_right, hkf j hj j hj, ite_eq_left rfl, mul_one]
        · intro i hi hij
          rw [inner_smul_right, hkf j hj i hi, ite_eq_right hij.symm, mul_zero]
      rw [this, sub_self]
    have hdo : d ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact hdk j j.property
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have : d = 0 := inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hdV hdo)
    exact sub_eq_zero.1 this
  have h1 : ∀ i ∈ S, 1 - C * ε ≤ ∑ γ ∈ J, (⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ).re := by
    intro i hi
    set p := ∑ γ ∈ J, ⟪e γ, k i⟫_ℂ • e γ with hp
    have hpf : ⟪p, f i⟫_ℂ = ∑ γ ∈ J, ⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ := by
      rw [hp, sum_inner]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [inner_smul_left, inner_conj_symm]
    have hsplit : ⟪k i - p, f i⟫_ℂ = 1 - ⟪p, f i⟫_ℂ := by
      rw [inner_sub_left, hkf i hi i hi, ite_eq_left rfl]
    have hb : ‖⟪k i - p, f i⟫_ℂ‖ ≤ ε * C :=
      (norm_inner_le_norm _ _).trans (mul_le_mul (hε i hi) (hfC i hi) (norm_nonneg _)
        ((norm_nonneg _).trans (hε i hi)))
    have := (Complex.re_le_norm _).trans hb
    rw [hsplit, hpf, Complex.sub_re, Complex.one_re, Complex.re_sum] at this
    linarith
  have h2 : ∀ γ ∈ J, ∑ i ∈ S, (⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ).re ≤ 1 := by
    intro γ _
    have heq : ∑ i ∈ S, ⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ = ⟪e γ, V.starProjection (e γ)⟫_ℂ := by
      rw [hP (e γ), inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (inner_smul_right _ _ _).symm
    rw [← Complex.re_sum, heq]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := V.norm_starProjection_apply_le (e γ)
    rw [he.1 γ] at this ⊢
    simpa using this
  calc (S.card : ℝ) * (1 - C * ε) = ∑ _i ∈ S, (1 - C * ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ∑ γ ∈ J, (⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ).re := Finset.sum_le_sum h1
    _ = ∑ γ ∈ J, ∑ i ∈ S, (⟪k i, e γ⟫_ℂ * ⟪e γ, f i⟫_ℂ).re := Finset.sum_comm
    _ ≤ ∑ _γ ∈ J, (1 : ℝ) := Finset.sum_le_sum h2
    _ = J.card := by simp

/-- Comparison for sampling: if every `g` with `‖g‖ ≤ 1` orthogonal to the `k i`, `i ∈ S`, satisfies
`|⟪e γ, g⟫| ≤ ε` for `γ ∈ J`, where the `e γ` are orthonormal, then `#J (1 - ε²) ≤ #S`. -/
theorem card_mul_le_of_forall_orthogonal {e : κ → H} (he : Orthonormal ℂ e) {S : Finset ι}
    {J : Finset κ} {k : ι → H} {ε : ℝ}
    (h : ∀ γ ∈ J, ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_ℂ = 0) → ‖⟪e γ, g⟫_ℂ‖ ≤ ε) :
    (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
  classical
  let V : Submodule ℂ H := Submodule.span ℂ (S.image k : Set H)
  have hkV : ∀ i ∈ S, k i ∈ V := fun i hi ↦
    Submodule.subset_span (Finset.mem_image_of_mem k hi)
  let v := stdOrthonormalBasis ℂ V
  have hdim : Module.finrank ℂ V ≤ S.card :=
    (finrank_span_finset_le_card _).trans Finset.card_image_le
  have h1 : ∀ γ ∈ J, 1 - ε ^ 2 ≤ ‖V.starProjection (e γ)‖ ^ 2 := by
    intro γ hγ
    set q := e γ - V.starProjection (e γ) with hq
    have hqV : q ∈ Vᗮ := V.sub_starProjection_mem_orthogonal _
    have hqε : ‖q‖ ≤ ε := by
      rcases eq_or_ne q 0 with h0 | h0
      · have := h γ hγ 0 (by simp) (by simp)
        simpa [h0] using this
      have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 h0
      have hg := h γ hγ ((‖q‖ : ℂ)⁻¹ • q) (by simp [norm_smul, hn]) fun i hi ↦ by
        rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal (hkV i hi) hqV, mul_zero]
      have heq : ⟪e γ, q⟫_ℂ = (‖q‖ : ℂ) ^ 2 := by
        have h2 : e γ = V.starProjection (e γ) + q := by rw [hq]; abel
        conv_lhs => rw [h2]
        rw [inner_add_left,
          Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem _) hqV, zero_add]
        exact inner_self_eq_norm_sq_to_K q
      rw [inner_smul_right, heq] at hg
      simpa [sq, hn] using hg
    have hpy := V.norm_sq_eq_add_norm_sq_starProjection (e γ)
    rw [he.1 γ, Submodule.starProjection_orthogonal_val] at hpy
    have : ‖q‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqε 2
    rw [← hq] at hpy
    linarith
  have h2 : ∀ x : H, ‖V.starProjection x‖ ^ 2 = ∑ m, ‖⟪x, (v m : H)⟫_ℂ‖ ^ 2 := by
    intro x
    rw [Submodule.starProjection_apply, Submodule.norm_coe, ← v.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [V.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm]
  calc (J.card : ℝ) * (1 - ε ^ 2) = ∑ _γ ∈ J, (1 - ε ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ ∈ J, ‖V.starProjection (e γ)‖ ^ 2 := Finset.sum_le_sum h1
    _ = ∑ m, ∑ γ ∈ J, ‖⟪e γ, (v m : H)⟫_ℂ‖ ^ 2 := by
      simp_rw [h2]
      rw [Finset.sum_comm]
    _ ≤ ∑ m, ‖(v m : H)‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ he.sum_inner_products_le _
    _ = Module.finrank ℂ V := by
      have : ∀ m, ‖(v m : H)‖ = 1 := fun m ↦ v.orthonormal.1 m
      simp [this]
    _ ≤ S.card := by exact_mod_cast hdim

end DHM

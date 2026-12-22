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
  sorry

/-- Comparison for sampling: if every `g` with `‖g‖ ≤ 1` orthogonal to the `k i`, `i ∈ S`, satisfies
`|⟪e γ, g⟫| ≤ ε` for `γ ∈ J`, where the `e γ` are orthonormal, then `#J (1 - ε²) ≤ #S`. -/
theorem card_mul_le_of_forall_orthogonal {e : κ → H} (he : Orthonormal ℂ e) {S : Finset ι}
    {J : Finset κ} {k : ι → H} {ε : ℝ}
    (h : ∀ γ ∈ J, ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_ℂ = 0) → ‖⟪e γ, g⟫_ℂ‖ ≤ ε) :
    (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card := by
  sorry

end DHM

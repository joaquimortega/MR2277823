/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import HarmonicMeasureDensities.Defs
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.PDE.Perron.Basic
public import TauCeti.Analysis.PDE.Harnack.Convergence
public import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple

/-!
# Harmonic measure of a bounded Dirichlet domain (p. 907)

Existence and uniqueness (Riesz representation), comparison with harmonic functions, and
harmonicity of `z ↦ ω(z, A, Ω)`.

## Implementation notes

* Uniqueness of `μ` is proved directly on `ℂ`: a bounded continuous `f` agrees `μ`-a.e. with the
  solution of the Dirichlet problem with data `f`, so the integral of `f` is determined.
* Existence uses `RealRMK.rieszMeasure` on the compact space `∂Ω`, then the image in `ℂ`.
* Harmonicity of `z ↦ ω(z, A, Ω)` is proved for closed `A` through the functions
  `max 0 (1 - n dist(·, A))`, and extended by the π-λ theorem; both limits are increasing (or
  decreasing) limits of harmonic functions, handled by Harnack's convergence theorem on balls.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal Topology ComplexConjugate CompactlySupported

namespace HMD

variable {Ω A : Set ℂ} {z : ℂ} {u v : ℂ → ℝ}

/-- The maximum principle for harmonic functions, in comparison form. -/
theorem le_of_le_frontier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (hv : HarmonicOnNhd v Ω) (hvc : ContinuousOn v (closure Ω))
    (h : ∀ w ∈ frontier Ω, u w ≤ v w) : ∀ w ∈ closure Ω, u w ≤ v w :=
  hu.subharmonicOn.le_of_le_frontier hΩ hb huc hv hvc h

/-- Two harmonic functions that are continuous up to the boundary and agree on it agree on the
closure. -/
private theorem eqOn_closure_of_eqOn_frontier (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω)) (hv : HarmonicOnNhd v Ω)
    (hvc : ContinuousOn v (closure Ω)) (h : EqOn u v (frontier Ω)) : EqOn u v (closure Ω) :=
  fun w hw ↦ le_antisymm
    (le_of_le_frontier hΩ hb hu huc hv hvc (fun _ hx ↦ (h hx).le) w hw)
    (le_of_le_frontier hΩ hb hv hvc hu huc (fun _ hx ↦ (h hx).ge) w hw)

/-- A harmonic measure is carried by the boundary. -/
private theorem IsHarmonicMeasure.ae_mem_frontier {μ : Measure ℂ}
    (hμ : IsHarmonicMeasure Ω z μ) : ∀ᵐ w ∂μ, w ∈ frontier Ω :=
  ae_iff.2 hμ.measure_compl_frontier

/-- The integral against a harmonic measure of a function equal on `∂Ω` to a solution of the
Dirichlet problem is the value of the solution. -/
private theorem IsHarmonicMeasure.integral_eq_of_eqOn {μ : Measure ℂ} {g : ℂ → ℝ}
    (hμ : IsHarmonicMeasure Ω z μ) (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (h : EqOn u g (frontier Ω)) : ∫ w, g w ∂μ = u z := by
  rw [← hμ.integral_eq u hu huc]
  exact integral_congr_ae (hμ.ae_mem_frontier.mono fun w hw ↦ (h hw).symm)

/-- Uniqueness of the harmonic measure. -/
private theorem IsHarmonicMeasure.unique {μ ν : Measure ℂ} (hμ : IsHarmonicMeasure Ω z μ)
    (hD : IsDirichletDomain Ω) (hν : IsHarmonicMeasure Ω z ν) : μ = ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  obtain ⟨u, hu, huc, hug⟩ := hD f f.continuous.continuousOn
  rw [hμ.integral_eq_of_eqOn hu huc hug, hν.integral_eq_of_eqOn hu huc hug]

/-- Existence of the harmonic measure, by the Riesz representation theorem on `∂Ω`. -/
private theorem exists_isHarmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) : ∃ μ, IsHarmonicMeasure Ω z μ := by
  have : CompactSpace (frontier Ω) := isCompact_iff_compactSpace.1
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  have hsol : ∀ f : C_c(frontier Ω, ℝ), ∃ u : ℂ → ℝ, HarmonicOnNhd u Ω ∧
      ContinuousOn u (closure Ω) ∧ ∀ x : frontier Ω, u x = f x := by
    intro f
    have hg : ContinuousOn (Function.extend Subtype.val f 0) (frontier Ω) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert f.continuous
      funext x
      exact Subtype.val_injective.extend_apply _ _ x
    obtain ⟨u, hu, huc, hug⟩ := hD _ hg
    exact ⟨u, hu, huc, fun x ↦ (hug x.property).trans (Subtype.val_injective.extend_apply _ _ x)⟩
  choose U hU hUc hUf using hsol
  -- every solution with boundary values `f` computes the functional at `f`
  have key : ∀ (f : C_c(frontier Ω, ℝ)) (u : ℂ → ℝ), HarmonicOnNhd u Ω →
      ContinuousOn u (closure Ω) → (∀ x : frontier Ω, u x = f x) → U f z = u z :=
    fun f u hu huc huf ↦ eqOn_closure_of_eqOn_frontier hΩ hb (hU f) (hUc f) hu huc
      (fun x hx ↦ (hUf f ⟨x, hx⟩).trans (huf ⟨x, hx⟩).symm) (subset_closure hz)
  let L : C_c(frontier Ω, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ U f z
      map_add' := fun f g ↦ key (f + g) (U f + U g) ((hU f).add (hU g)) ((hUc f).add (hUc g))
        fun x ↦ by simp [hUf]
      map_smul' := fun c f ↦ key (c • f) (c • U f) ((hU f).const_smul (c := c))
        ((hUc f).const_smul c) fun x ↦ by simp [hUf] }
  have hL : ∀ f, 0 ≤ f → 0 ≤ L f := fun f hf ↦
    le_of_le_frontier (u := fun _ ↦ 0) hΩ hb (fun _ _ ↦ harmonicAt_const 0) continuousOn_const
      (hU f) (hUc f) (fun x hx ↦ (hf ⟨x, hx⟩).trans_eq (hUf f ⟨x, hx⟩).symm) z (subset_closure hz)
  let ν := RealRMK.rieszMeasure (PositiveLinearMap.mk₀ L hL)
  have hint : ∀ u : ℂ → ℝ, HarmonicOnNhd u Ω → ContinuousOn u (closure Ω) →
      ∫ w, u w ∂(ν.map Subtype.val) = u z := by
    intro u hu huc
    let f : C_c(frontier Ω, ℝ) :=
      ⟨⟨fun x ↦ u x, (huc.mono frontier_subset_closure).domRestrict⟩,
        HasCompactSupport.of_compactSpace _⟩
    rw [(MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).integral_map]
    exact (RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ L hL) f).trans
      (key f u hu huc fun _ ↦ rfl)
  have hfr : (ν.map Subtype.val) (frontier Ω)ᶜ = 0 := by
    rw [(MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).map_apply]
    simp
  have : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have h1 : (ν.map Subtype.val).real univ = 1 := by
    simpa using hint (fun _ ↦ 1) (fun _ _ ↦ harmonicAt_const 1) continuousOn_const
  refine ⟨ν.map Subtype.val, ⟨⟨?_⟩, hfr, hint⟩⟩
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at h1

/-- **Harmonic measure exists and is unique** on a bounded Dirichlet domain (p. 907). -/
theorem existsUnique_isHarmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) : ∃! μ, IsHarmonicMeasure Ω z μ := by
  obtain ⟨μ, hμ⟩ := exists_isHarmonicMeasure hΩ hb hD hz
  exact ⟨μ, hμ, fun ν hν ↦ hν.unique hD hμ⟩

/-- On a bounded Dirichlet domain `harmonicMeasure Ω z` is the harmonic measure at `z`. -/
theorem isHarmonicMeasure_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) :
    IsHarmonicMeasure Ω z (harmonicMeasure Ω z) := by
  have h := (existsUnique_isHarmonicMeasure hΩ hb hD hz).exists
  rw [harmonicMeasure, dite_eq_left h]
  exact h.choose_spec

/-- A function continuous on `closure Ω` is integrable for the harmonic measure. -/
private theorem IsHarmonicMeasure.integrable {μ : Measure ℂ} (hμ : IsHarmonicMeasure Ω z μ)
    (hb : Bornology.IsBounded Ω) (huc : ContinuousOn u (closure Ω)) : Integrable u μ := by
  have := hμ.isProbabilityMeasure
  have h : IntegrableOn u (frontier Ω) μ := (huc.mono frontier_subset_closure).integrableOn_compact
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hμ.ae_mem_frontier] at h

/-- A harmonic function that is nonnegative on `∂Ω` and at least `1` on `A` is a majorant of the
harmonic measure of `A`. -/
theorem harmonicMeasure_le (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h0 : ∀ w ∈ frontier Ω, 0 ≤ u w)
    (h1 : ∀ w ∈ frontier Ω, w ∈ A → 1 ≤ u w) : (harmonicMeasure Ω z).real A ≤ u z := by
  have hμ := isHarmonicMeasure_harmonicMeasure hΩ hb hD hz
  have := hμ.isProbabilityMeasure
  rw [← hμ.integral_eq u hu huc, ← integral_indicator_one hA]
  refine integral_mono_ae ((integrable_const 1).indicator hA) (hμ.integrable hb huc) ?_
  filter_upwards [hμ.ae_mem_frontier] with w hw
  by_cases hwA : w ∈ A
  · simpa [hwA] using h1 w hw hwA
  · simpa [hwA] using h0 w hw

/-- A harmonic function that is at most `1` on `∂Ω` and nonpositive on `∂Ω \ A` is a minorant of
the harmonic measure of `A`. -/
theorem le_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hz : z ∈ Ω) (hA : MeasurableSet A) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω)) (h1 : ∀ w ∈ frontier Ω, u w ≤ 1)
    (h0 : ∀ w ∈ frontier Ω, w ∉ A → u w ≤ 0) : u z ≤ (harmonicMeasure Ω z).real A := by
  have hμ := isHarmonicMeasure_harmonicMeasure hΩ hb hD hz
  have := hμ.isProbabilityMeasure
  rw [← hμ.integral_eq u hu huc, ← integral_indicator_one hA]
  refine integral_mono_ae (hμ.integrable hb huc) ((integrable_const 1).indicator hA) ?_
  filter_upwards [hμ.ae_mem_frontier] with w hw
  by_cases hwA : w ∈ A
  · simpa [hwA] using h1 w hw
  · simpa [hwA] using h0 w hw hwA

/-- Harmonicity on an open set only depends on the values on the set. -/
private theorem _root_.InnerProductSpace.HarmonicOnNhd.congr_of_isOpen (hΩ : IsOpen Ω)
    (hu : HarmonicOnNhd u Ω) (h : EqOn v u Ω) : HarmonicOnNhd v Ω := fun x hx ↦
  (harmonicAt_congr_nhds (h.eventuallyEq_of_mem (hΩ.mem_nhds hx))).2 (hu x hx)

/-- A pointwise limit of an increasing sequence of harmonic functions is harmonic
(Harnack's convergence theorem on balls). -/
private theorem harmonicOnNhd_of_monotone_of_tendsto {F : ℕ → ℂ → ℝ} (hΩ : IsOpen Ω)
    (hF : ∀ n, HarmonicOnNhd (F n) Ω) (hmono : ∀ w ∈ Ω, Monotone fun n ↦ F n w)
    (hlim : ∀ w ∈ Ω, Tendsto (fun n ↦ F n w) atTop (𝓝 (u w))) : HarmonicOnNhd u Ω := by
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hbdd : ∀ w ∈ Ω, BddAbove (range fun n ↦ F n w) := fun w hw ↦
    ⟨u w, forall_mem_range.2 fun n ↦ (hmono w hw).ge_of_tendsto (hlim w hw) n⟩
  have hsup := TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball
    (convex_ball x ε).isPreconnected (fun n ↦ (hF n).mono hsub)
    (fun w hw ↦ hmono w (hsub hw)) (mem_ball_self hε) (hbdd x hx)
  refine hsup.congr_of_isOpen isOpen_ball (v := u) (fun w hw ↦ ?_) x (mem_ball_self hε)
  exact tendsto_nhds_unique (hlim w (hsub hw))
    (tendsto_atTop_ciSup (hmono w (hsub hw)) (hbdd w (hsub hw)))

/-- Harmonicity of `z ↦ ω(z, A, Ω)` for closed `A`. -/
private theorem harmonicOnNhd_harmonicMeasure_of_isClosed (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hD : IsDirichletDomain Ω) (hA : IsClosed A) :
    HarmonicOnNhd (fun z ↦ (harmonicMeasure Ω z).real A) Ω := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  -- continuous functions decreasing to the indicator of `A`
  let f : ℕ → ℂ → ℝ := fun n w ↦ max 0 (1 - n * infDist w A)
  have hfc : ∀ n, Continuous (f n) := fun n ↦
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt A)))
  have hfa : ∀ w, Antitone fun n ↦ f n w := fun w m n hmn ↦
    max_le_max le_rfl (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) infDist_nonneg) _)
  have hflim : ∀ w, Tendsto (fun n ↦ f n w) atTop (𝓝 (A.indicator 1 w)) := by
    intro w
    by_cases hw : w ∈ A
    · simp [f, hw, infDist_zero_of_mem hw]
    · have hpos : 0 < infDist w A := (hA.notMem_iff_infDist_pos hne).1 hw
      rw [indicator_of_notMem hw]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
        with n hn
      exact (max_eq_left (sub_nonpos.2 hn)).symm
  choose U hU hUc hUf using fun n ↦ hD (f n) (hfc n).continuousOn
  have hanti : ∀ w ∈ Ω, Antitone fun n ↦ U n w := fun w hw m n hmn ↦
    le_of_le_frontier hΩ hb (hU n) (hUc n) (hU m) (hUc m)
      (fun x hx ↦ by rw [hUf n hx, hUf m hx]; exact hfa x hmn) w (subset_closure hw)
  have hlim : ∀ w ∈ Ω, Tendsto (fun n ↦ U n w) atTop (𝓝 ((harmonicMeasure Ω w).real A)) := by
    intro w hw
    have hμ := isHarmonicMeasure_harmonicMeasure hΩ hb hD hw
    have := hμ.isProbabilityMeasure
    rw [← integral_indicator_one hA.measurableSet]
    refine Tendsto.congr (fun n ↦ hμ.integral_eq_of_eqOn (hU n) (hUc n) (hUf n))
      (tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ (hfc n).aestronglyMeasurable) (integrable_const 1) (fun n ↦ ?_)
        (.of_forall hflim))
    refine .of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self 1 (mul_nonneg n.cast_nonneg infDist_nonneg))
  have h := harmonicOnNhd_of_monotone_of_tendsto (F := fun n ↦ -U n)
    (u := -fun w ↦ (harmonicMeasure Ω w).real A) hΩ (fun n ↦ (hU n).neg)
    (fun w hw ↦ (hanti w hw).neg) (fun w hw ↦ (hlim w hw).neg)
  simpa using h.neg

/-- `z ↦ ω(z, A, Ω)` is harmonic in `Ω` for every Borel set `A` (p. 907). -/
theorem harmonicOnNhd_harmonicMeasure (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    HarmonicOnNhd (fun z ↦ (harmonicMeasure Ω z).real A) Ω := by
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ ↦ HarmonicOnNhd (fun z ↦ (harmonicMeasure Ω z).real B) Ω)
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    ?_ (fun B hB ↦ harmonicOnNhd_harmonicMeasure_of_isClosed hΩ hb hD hB) ?_ ?_ A hA
  · simp
  · intro B hB h
    refine HarmonicOnNhd.congr_of_isOpen hΩ
      (u := (fun _ ↦ 1) - fun z ↦ (harmonicMeasure Ω z).real B)
      (HarmonicOnNhd.sub (fun _ _ ↦ harmonicAt_const 1) h) fun w hw ↦ ?_
    have := (isHarmonicMeasure_harmonicMeasure hΩ hb hD hw).isProbabilityMeasure
    exact probReal_compl_eq_one_sub hB
  · intro f hdisj hf h
    have hsum : ∀ n, HarmonicOnNhd
        (fun z ↦ ∑ i ∈ Finset.range n, (harmonicMeasure Ω z).real (f i)) Ω :=
      fun _ ↦ HarmonicOnNhd.sum fun i _ ↦ h i
    refine harmonicOnNhd_of_monotone_of_tendsto hΩ hsum
      (fun _ _ _ _ hmn ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun _ _ _ ↦ measureReal_nonneg) fun w hw ↦ ?_
    have := (isHarmonicMeasure_harmonicMeasure hΩ hb hD hw).isProbabilityMeasure
    have hne : ∑' i, harmonicMeasure Ω w (f i) ≠ ∞ := by
      rw [← measure_iUnion hdisj hf]
      exact measure_ne_top _ _
    rw [measureReal_def, measure_iUnion hdisj hf,
      ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
    exact (ENNReal.summable_toReal hne).hasSum.tendsto_sum_nat

/-- `z ↦ ω(z, A, Ω)` is either identically `0` or strictly positive on a connected `Ω`
(p. 907). -/
theorem harmonicMeasure_eq_zero_or_pos (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hb : Bornology.IsBounded Ω) (hD : IsDirichletDomain Ω) (hA : MeasurableSet A) :
    (∀ z ∈ Ω, (harmonicMeasure Ω z).real A = 0) ∨
      ∀ z ∈ Ω, 0 < (harmonicMeasure Ω z).real A :=
  TauCeti.eq_zero_on_or_pos_on_of_harmonicOnNhd_of_nonneg hΩ hc
    (harmonicOnNhd_harmonicMeasure hΩ hb hD hA) fun _ _ ↦ measureReal_nonneg

end HMD

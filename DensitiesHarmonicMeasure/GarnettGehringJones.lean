/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import HarmonicMeasureDensities.Champagne
public import InterpolationConstant.Duality
public import TauCeti.Analysis.PDE.Harnack.Planar

/-!
# The theorem of Garnett, Gehring and Jones: Theorem 3.1 (M12)

Carleson's theorem is transported from the half-plane, and the harmonic measure condition is
compared with Carleson's condition by the maximum principle.

## Implementation notes

In `exists_sum_green_le_of_harmonicMeasure` the constants are first normalized (`δ ≤ 1/2`,
`ε ≤ 1`, and the radius `c' = min c (δ ε / (2 + ε))`), so that the factor of the recursion for the
largest sum is explicitly less than `1`. In `theorem3_1` the harmonic measures are bounded below
by `1/2` for a small enough radius.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric InnerProductSpace
open scoped ENNReal NNReal Topology ComplexConjugate

namespace DHM

open HMD (𝔻)

variable {Λ : Set ℂ} {c : ℝ}

/-- The inverse Cayley transform `w ↦ i (1 + w) / (1 - w)` carries the pseudohyperbolic distance
of the disk to that of the upper half-plane. -/
private theorem pdist_cayley {w w' : ℂ} (hw : w ∈ 𝔻) (hw' : w' ∈ 𝔻) :
    CI.pdist (I * (1 + w) / (1 - w)) (I * (1 + w') / (1 - w')) = HMD.rho w w' := by
  have hne : ∀ x ∈ 𝔻, 1 - x ≠ 0 := fun x hx h ↦ by
    rw [sub_eq_zero] at h
    simp [← h] at hx
  have h1 := hne w hw
  have h2 := hne w' hw'
  have h3 : 1 - conj w' ≠ 0 := by
    simpa using (map_ne_zero (starRingEnd ℂ)).2 h2
  have h4 : 1 - w * conj w' ≠ 0 := fun h ↦ by
    rw [sub_eq_zero] at h
    have h5 := congrArg norm h
    rw [norm_one, norm_mul, RCLike.norm_conj] at h5
    have := norm_nonneg w'
    have := mem_ball_zero_iff.1 hw
    have := mem_ball_zero_iff.1 hw'
    have : ‖w‖ * ‖w'‖ < 1 := by nlinarith [norm_nonneg w]
    exact this.ne h5.symm
  have e1 : I * (1 + w) / (1 - w) - I * (1 + w') / (1 - w') =
      2 * I * (w - w') / ((1 - w) * (1 - w')) := by
    rw [div_sub_div _ _ h1 h2]
    ring
  have e2 : I * (1 + w) / (1 - w) - conj (I * (1 + w') / (1 - w')) =
      2 * I * (1 - w * conj w') / ((1 - w) * (1 - conj w')) := by
    rw [map_div₀, map_mul, conj_I, map_add, map_sub, map_one, div_sub_div _ _ h1 h3]
    ring
  have n1 : ‖1 - conj w'‖ = ‖1 - w'‖ := by
    rw [← RCLike.norm_conj (1 - w'), map_sub, map_one]
  have n2 : ‖1 - w * conj w'‖ = ‖1 - w' * conj w‖ := by
    rw [← RCLike.norm_conj (1 - w' * conj w), map_sub, map_one, map_mul, conj_conj, mul_comm]
  have n3 : ‖1 - w‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have n4 : ‖1 - w'‖ ≠ 0 := norm_ne_zero_iff.2 h2
  have n5 : ‖1 - w' * conj w‖ ≠ 0 := n2 ▸ norm_ne_zero_iff.2 h4
  rw [CI.pdist, HMD.rho, e1, e2]
  simp only [norm_div, norm_mul, n1, n2]
  field_simp

/-- Interpolation in the disk is interpolation in the upper half-plane of the Cayley images. -/
private theorem isInterpolatingHInf_iff_cayley (hΛ : Λ ⊆ 𝔻) :
    IsInterpolatingHInf Λ ↔
      CI.IsInterpolating fun a : Λ ↦ I * (1 + (a : ℂ)) / (1 - (a : ℂ)) := by
  classical
  have hκ := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball
  have hl := TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet
  have hinv : ∀ a ∈ Λ, (I * (1 + a) / (1 - a) - I) / (I * (1 + a) / (1 - a) + I) = a := by
    refine fun a ha ↦ TauCeti.sub_I_div_add_I_I_mul_one_add_div_one_sub ?_
    rintro rfl
    simpa using hΛ ha
  constructor
  · intro h w ⟨K, hK⟩
    set v : ℂ → ℂ := fun z ↦ if hz : z ∈ Λ then w ⟨z, hz⟩ else 0 with hv
    obtain ⟨f, hf, ⟨C, hC⟩, hfv⟩ := h v ⟨K, fun a ha ↦ by
      simp only [hv, dite_eq_left ha]; exact hK _⟩
    refine ⟨fun z ↦ f ((z - I) / (z + I)), hf.comp (fun z hz ↦ ?_) hl.mapsTo,
      ⟨C, fun z hz ↦ hC _ (hl.mapsTo hz)⟩, fun a ↦ ?_⟩
    · have h0 : z + I ≠ 0 := fun h0 ↦ by
        have h1 : (z + I).im = 0 := by rw [h0, zero_im]
        rw [add_im, I_im] at h1
        have h2 : 0 < z.im := hz
        linarith
      fun_prop (disch := assumption)
    · simp only [hinv a a.property, hfv a a.property, hv, dite_eq_left a.property, Subtype.coe_eta]
  · intro h v ⟨K, hK⟩
    obtain ⟨f, hf, ⟨C, hC⟩, hfv⟩ := h (fun a ↦ v a) ⟨K, fun a ↦ hK a a.property⟩
    refine ⟨fun w ↦ f (I * (1 + w) / (1 - w)), hf.comp (fun w hw ↦ ?_) hκ.mapsTo,
      ⟨C, fun w hw ↦ hC _ (hκ.mapsTo hw)⟩, fun a ha ↦ hfv ⟨a, ha⟩⟩
    have h0 : 1 - w ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero] at h0
      simp [← h0] at hw
    fun_prop (disch := assumption)

/-- **Carleson's interpolation theorem** in the disk, with sums of Green functions: a separated `Λ`
is interpolating for `H^∞` if and only if the sums `∑_{a ≠ b} log 1/ρ(a, b)` are bounded. -/
theorem isInterpolatingHInf_iff_exists_sum_green_le (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔
      ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) → ∑ a ∈ F, HMD.green a b ≤ K := by
  have : Countable Λ := hΛ.countable.to_subtype
  set Z : Λ → ℂ := fun a ↦ I * (1 + (a : ℂ)) / (1 - (a : ℂ)) with hZdef
  have hmem : ∀ a : Λ, Z a ∈ UpperHalfPlane.upperHalfPlaneSet := fun a ↦
    TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo (hΛ.subset a.property)
  have hZ : CI.IsSequence Z :=
    ⟨fun a b h ↦ Subtype.ext (TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.injOn
      (hΛ.subset a.property) (hΛ.subset b.property) h), hmem⟩
  rw [isInterpolatingHInf_iff_cayley hΛ.subset, ← hZdef,
    CI.isInterpolating_iff_carlesonDelta_pos hZ]
  have hpd : ∀ j k : Λ, CI.pdist (Z j) (Z k) = HMD.rho k j := fun j k ↦ by
    rw [HMD.rho_comm]
    exact pdist_cayley (hΛ.subset j.property) (hΛ.subset k.property)
  -- the sum of Green functions is minus the logarithm of the partial Blaschke product
  have hlog : ∀ (j : Λ) (S : Finset {k : Λ // k ≠ j}),
      0 < ∏ k ∈ S, CI.pdist (Z j) (Z k.val) ∧
        ∑ k ∈ S, HMD.green (k.val : ℂ) j = -Real.log (∏ k ∈ S, CI.pdist (Z j) (Z k.val)) := by
    intro j S
    have hpos : ∀ k ∈ S, 0 < CI.pdist (Z j) (Z k.val) := fun k _ ↦ by
      rw [hpd]
      exact HMD.rho_pos (hΛ.subset k.val.property) (ball_subset_closedBall (hΛ.subset j.property))
        fun h ↦ k.property (Subtype.ext h)
    refine ⟨Finset.prod_pos hpos, ?_⟩
    rw [Real.log_prod fun k hk ↦ (hpos k hk).ne', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hpd, HMD.green]
  constructor
  · intro h
    obtain ⟨δ, -, hδ0, hδ⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
    rw [ENNReal.ofReal_pos] at hδ0
    refine ⟨-Real.log δ, fun b hb F hF ↦ ?_⟩
    set j : Λ := ⟨b, hb⟩
    set f : {k : Λ // k ≠ j} → ℂ := fun k ↦ (k.val : ℂ)
    have hfi : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
    set S := F.preimage f hfi.injOn
    have hS : ∑ k ∈ S, HMD.green (f k) b = ∑ a ∈ F, HMD.green a b :=
      Finset.sum_preimage f F hfi.injOn (fun a ↦ HMD.green a b) fun a ha hr ↦
        absurd ⟨⟨⟨a, (hF a ha).1⟩, fun h ↦ (hF a ha).2 (congrArg Subtype.val h)⟩, rfl⟩ hr
    have hle : δ ≤ ∏ k ∈ S, CI.pdist (Z j) (Z k.val) := by
      have h1 : ENNReal.ofReal δ ≤ ENNReal.ofReal (CI.blaschkeAt Z j (Z j)) :=
        hδ.le.trans (iInf_le _ j)
      rw [ENNReal.ofReal_le_ofReal_iff (CI.blaschkeAt_nonneg _ _ _)] at h1
      exact h1.trans (CI.blaschkeAt_le_prod hZ j (hmem j) S)
    rw [← hS, (hlog j S).2]
    exact neg_le_neg (Real.log_le_log hδ0 hle)
  · rintro ⟨K, hK⟩
    refine (ENNReal.ofReal_pos.2 (Real.exp_pos (-K))).trans_le (le_iInf fun j ↦ ?_)
    refine ENNReal.ofReal_le_ofReal
      (ge_of_tendsto' (CI.hasProd_blaschkeAt hZ j (hmem j)) fun S ↦ ?_)
    have hinj : Function.Injective fun k : {k : Λ // k ≠ j} ↦ (k.val : ℂ) :=
      Subtype.val_injective.comp Subtype.val_injective
    have h1 := hK j j.property (S.image fun k ↦ (k.val : ℂ)) fun a ha ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨k.val.property, fun h ↦ k.property (Subtype.ext h)⟩
    rw [Finset.sum_image hinj.injOn, (hlog j S).2, neg_le] at h1
    exact (Real.le_log_iff_exp_le (hlog j S).1).1 h1

/-- For a point `z` of the disk outside a Dirichlet domain `Ω ⊆ 𝔻`, the harmonic measure of
the circle is `0`, by the conventions of the definition. -/
theorem harmonicMeasure_sphere_eq_zero_of_notMem {Ω : Set ℂ} (hΩ𝔻 : Ω ⊆ 𝔻)
    (hD : HMD.IsDirichletDomain Ω) {z : ℂ} (hz : z ∈ 𝔻) (hzΩ : z ∉ Ω) :
    (HMD.harmonicMeasure Ω z).real (sphere (0 : ℂ) 1) = 0 := by
  by_cases h : ∃ μ, HMD.IsHarmonicMeasure Ω z μ
  swap
  · simp [HMD.harmonicMeasure, h]
  have hμ : HMD.IsHarmonicMeasure Ω z (HMD.harmonicMeasure Ω z) := by
    rw [HMD.harmonicMeasure, dite_eq_left h]; exact h.choose_spec
  set μ := HMD.harmonicMeasure Ω z
  have := hμ.isProbabilityMeasure
  have hfr : ∀ᵐ w ∂μ, w ∈ frontier Ω := hμ.measure_compl_frontier
  by_cases hzc : z ∈ closure Ω
  · obtain ⟨v, hv, hvc, hvf⟩ := hD (fun w ↦ ‖w - z‖) (by fun_prop)
    have hzf : z ∈ frontier Ω := ⟨hzc, fun h ↦ hzΩ (interior_subset h)⟩
    have h0 : ∫ w, v w ∂μ = 0 := by
      rw [hμ.integral_eq v hv hvc, hvf hzf]; simp
    have hae : v =ᵐ[μ] fun w ↦ ‖w - z‖ := hfr.mono fun w hw ↦ hvf hw
    rw [integral_congr_ae hae] at h0
    have hint : Integrable (fun w ↦ ‖w - z‖) μ := by
      refine Integrable.of_bound (by fun_prop) 2 (hfr.mono fun w hw ↦ ?_)
      have h1 : w ∈ closedBall (0 : ℂ) 1 :=
        closure_minimal (hΩ𝔻.trans ball_subset_closedBall) isClosed_closedBall hw.1
      have h2 := mem_closedBall_zero_iff.1 h1
      have h3 := mem_ball_zero_iff.1 hz
      rw [norm_norm]
      linarith [norm_sub_le w z]
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint] at h0
    rw [measureReal_eq_zero_iff]
    refine measure_mono_null (fun w hw ↦ ?_) h0
    simp only [mem_compl_iff, mem_ofPred_eq, Pi.zero_apply, norm_eq_zero, sub_eq_zero]
    rintro rfl
    rw [mem_sphere_zero_iff_norm] at hw
    exact (mem_ball_zero_iff.1 hz).ne hw
  · exfalso
    have key := hμ.integral_eq (fun w ↦ if w = z then 1 else 0) (fun w hw ↦ by
        have hwz : w ≠ z := fun h ↦ hzΩ (h ▸ hw)
        refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ (0 : ℝ)) ?_).2 (harmonicAt_const _)
        filter_upwards [isOpen_ne.mem_nhds hwz] with x hx using ite_eq_right hx)
      ((continuousOn_const (c := (0 : ℝ))).congr fun w hw ↦ by
        rw [ite_eq_right]; rintro rfl; exact hzc hw)
    have : ∫ w, (if w = z then (1 : ℝ) else 0) ∂μ = 0 :=
      integral_eq_zero_of_ae (hfr.mono fun w hw ↦ by
        change (if w = z then (1 : ℝ) else 0) = 0
        rw [ite_eq_right]; rintro rfl; exact hzc hw.1)
    rw [this] at key
    simp at key

/-- Harnack's inequality for the Green function near a point `a`, with a constant that tends to `1`:
if `ρ(a, b) ≥ δ` and `ρ(a, z) ≤ c < δ`, then `g(b, z) ≤ (δ + c)/(δ - c) g(b, a)`. -/
theorem green_le_mul_green {a b z : ℂ} {δ : ℝ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻)
    (hc : c < δ) (hab : δ ≤ HMD.rho a b) (haz : HMD.rho a z ≤ c) :
    HMD.green b z ≤ (δ + c) / (δ - c) * HMD.green b a := by
  have hδ1 : δ < 1 := hab.trans_lt (HMD.rho_lt_one ha hb)
  have hsub : ball (0 : ℂ) δ ⊆ 𝔻 := ball_subset_ball hδ1.le
  have hbm := HMD.mob_mem ha hb
  have hh : HarmonicOnNhd (HMD.green (HMD.mob a b)) (ball (0 : ℂ) δ) := fun w hw ↦
    HMD.harmonicOnNhd_green hbm w ⟨hsub hw, fun h ↦ by
      rw [mem_singleton_iff] at h
      rw [mem_ball_zero_iff, h, HMD.norm_mob] at hw
      exact absurd hw (not_lt.2 hab)⟩
  have hw : HMD.mob a z ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, HMD.norm_mob]; linarith
  have := (hh.harnack_inequality_center
    (fun w hw ↦ HMD.green_nonneg hbm (ball_subset_closedBall (hsub hw))) hw).2
  rw [sub_zero, HMD.norm_mob, HMD.green_mob_mob ha hb hz, ← HMD.mob_self a,
    HMD.green_mob_mob ha hb ha] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_
    (HMD.green_nonneg hb (ball_subset_closedBall ha)))
  have := HMD.rho_nonneg a z
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

/-- The harmonic measure condition passes to finitely many points and to a smaller radius: there is
a harmonic function `u` in the champagne domain of `S` and `c'`, with the boundary values `1` on the
circle and `0` on the bubbles, such that `u(b) ≥ ε`. -/
private theorem exists_outer_solution_ge (hΛ : HMD.IsSeparatedSeq Λ) {b : ℂ} (hbD : b ∈ 𝔻)
    {c' ε : ℝ} (hc'0 : 0 < c') (hc'c : c' ≤ c) (hc1 : c < 1) (hε : 0 < ε)
    (h : ε ≤ (HMD.harmonicMeasure (HMD.champagne Λ fun _ ↦ c) b).real (sphere (0 : ℂ) 1))
    {S : Finset ℂ} (hS : (S : Set ℂ) ⊆ Λ) :
    b ∈ HMD.champagne (S : Set ℂ) (fun _ ↦ c') ∧ ∃ u : ℂ → ℝ,
      HarmonicOnNhd u (HMD.champagne (S : Set ℂ) fun _ ↦ c') ∧
      ContinuousOn u (closure (HMD.champagne (S : Set ℂ) fun _ ↦ c')) ∧
      (∀ w ∈ closure (HMD.champagne (S : Set ℂ) fun _ ↦ c'), w ∈ sphere (0 : ℂ) 1 → u w = 1) ∧
      (∀ w ∈ closure (HMD.champagne (S : Set ℂ) fun _ ↦ c'), ∀ a ∈ S, HMD.rho a w = c' →
        u w = 0) ∧ ε ≤ u b := by
  have hc0 : 0 < c := hc'0.trans_le hc'c
  have hSD : (S : Set ℂ) ⊆ 𝔻 := hS.trans hΛ.subset
  have hbc : b ∈ HMD.champagne Λ fun _ ↦ c := by
    by_contra hn
    rw [harmonicMeasure_sphere_eq_zero_of_notMem (Ω := HMD.champagne Λ fun _ ↦ c) sdiff_subset
      (HMD.isDirichletDomain_champagne hΛ hc1 (fun _ _ ↦ hc0) fun _ _ ↦ le_rfl) hbD hn] at h
    exact h.not_gt hε
  have hbcS : b ∈ HMD.champagne (S : Set ℂ) fun _ ↦ c :=
    HMD.mem_champagne.2 ⟨hbD, fun a ha ↦ (HMD.mem_champagne.1 hbc).2 a (hS ha)⟩
  have hsub : HMD.champagne (S : Set ℂ) (fun _ ↦ c) ⊆ HMD.champagne (S : Set ℂ) fun _ ↦ c' :=
    fun w hw ↦ HMD.mem_champagne.2 ⟨(HMD.mem_champagne.1 hw).1,
      fun a ha ↦ hc'c.trans_lt ((HMD.mem_champagne.1 hw).2 a ha)⟩
  have hsepS := HMD.isSeparatedSeq_of_finite S.finite_toSet hSD
  obtain ⟨u, hu, huc, -, hucirc, hubub, hueq⟩ := HMD.exists_outer_solution (r := fun _ ↦ c)
    S.finite_toSet hSD (fun _ _ ↦ hc0) fun _ _ ↦ hc1
  obtain ⟨u', hu', hu'c, hu'01, hu'circ, hu'bub, -⟩ :=
    HMD.exists_outer_solution (r := fun _ ↦ c') S.finite_toSet hSD (fun _ _ ↦ hc'0)
      fun _ _ ↦ hc'c.trans_lt hc1
  refine ⟨hsub hbcS, u', hu', hu'c, hu'circ, hu'bub, ?_⟩
  have h1 : ε ≤ u b := by
    rw [← hueq b hbcS]
    exact h.trans (HMD.harmonicMeasure_champagne_mono (r := fun _ ↦ c) hΛ hc1
      (fun _ _ ↦ hc0) (fun _ _ ↦ le_rfl) S.finite_toSet hS hbc)
  refine h1.trans (HMD.le_of_le_frontier
    (HMD.isOpen_champagne (r := fun _ ↦ c) hsepS hc1 fun _ _ ↦ le_rfl)
    (HMD.isBounded_champagne _ _) hu huc (hu'.mono hsub)
    (hu'c.mono (closure_mono hsub)) (fun w hw ↦ ?_) b (subset_closure hbcS))
  have hwc := frontier_subset_closure hw
  have hwc' := closure_mono hsub hwc
  rcases HMD.mem_frontier_champagne (r := fun _ ↦ c) hsepS hc1 (fun _ _ ↦ le_rfl) hw
    with h3 | ⟨-, a, ha, haw⟩
  · rw [hucirc w hwc h3, hu'circ w hwc' h3]
  · rw [hubub w hwc a ha haw]
    exact (hu'01 w hwc').1

/-- The maximum principle for `∑_{a ∈ S} g(a, z)` in a champagne domain: if the sum is at most `m`
on the bubbles, it is at most `m (1 - u)`, where `u` has the boundary values `1` on the circle and
`0` on the bubbles. -/
private theorem sum_green_le_mul_one_sub {S : Finset ℂ} (hSD : (S : Set ℂ) ⊆ 𝔻) (hc0 : 0 < c)
    (hc1 : c < 1) {u : ℂ → ℝ} (hu : HarmonicOnNhd u (HMD.champagne (S : Set ℂ) fun _ ↦ c))
    (huc : ContinuousOn u (closure (HMD.champagne (S : Set ℂ) fun _ ↦ c)))
    (hucirc : ∀ w ∈ closure (HMD.champagne (S : Set ℂ) fun _ ↦ c), w ∈ sphere (0 : ℂ) 1 → u w = 1)
    (hubub : ∀ w ∈ closure (HMD.champagne (S : Set ℂ) fun _ ↦ c), ∀ a ∈ S, HMD.rho a w = c →
      u w = 0) {m : ℝ}
    (hm : ∀ z ∈ 𝔻, ∀ a ∈ S, HMD.rho a z = c → ∑ x ∈ S, HMD.green x z ≤ m) {b : ℂ}
    (hb : b ∈ HMD.champagne (S : Set ℂ) fun _ ↦ c) :
    ∑ a ∈ S, HMD.green a b ≤ m * (1 - u b) := by
  have hsepS := HMD.isSeparatedSeq_of_finite S.finite_toSet hSD
  refine HMD.le_of_le_frontier (u := fun w ↦ ∑ a ∈ S, HMD.green a w)
    (v := fun w ↦ m * (1 - u w))
    (HMD.isOpen_champagne (r := fun _ ↦ c) hsepS hc1 fun _ _ ↦ le_rfl)
    (HMD.isBounded_champagne _ _) ?_ ?_ ?_ ?_ (fun z hz ↦ ?_) b (subset_closure hb)
  · refine HMD.harmonicOnNhd_sum_green (fun a ha ↦ hSD ha) sdiff_subset fun a ha haw ↦ ?_
    have := (HMD.mem_champagne.1 haw).2 a ha
    rw [HMD.rho_self] at this
    exact lt_asymm hc0 this
  · refine HMD.continuousOn_sum_green (fun a ha ↦ hSD ha)
      (HMD.closure_champagne_subset _ _) fun a ha haw ↦ ?_
    have := HMD.le_rho_of_mem_closure (r := fun _ ↦ c) hSD (Finset.mem_coe.2 ha) haw
    rw [HMD.rho_self] at this
    exact this.not_gt hc0
  · exact fun w hw ↦ ((harmonicAt_const (1 : ℝ)).sub (hu w hw)).const_smul (c := m)
  · exact continuousOn_const.mul (continuousOn_const.sub huc)
  have hzc := frontier_subset_closure hz
  rcases HMD.mem_frontier_champagne (r := fun _ ↦ c) hsepS hc1 (fun _ _ ↦ le_rfl) hz
    with h3 | ⟨hzD, a, ha, haz⟩
  · rw [hucirc z hzc h3, sub_self, mul_zero]
    exact (Finset.sum_eq_zero fun a ha ↦
      HMD.green_eq_zero_of_mem_sphere (hSD ha) h3).le
  · rw [hubub z hzc a ha haz, sub_zero, mul_one]
    exact hm z hzD a ha haz

/-- If the harmonic measures of `∂𝔻` in the domains `𝔻 \ ⋃_{a ≠ b} D(a, c)` at the points `b ∈ Λ`
are bounded below, then the sums of Green functions are bounded. -/
theorem exists_sum_green_le_of_harmonicMeasure (hΛ : HMD.IsSeparatedSeq Λ) (hc : c ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ b ∈ Λ, ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
      (sphere (0 : ℂ) 1)) :
    ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) →
      ∑ a ∈ F, HMD.green a b ≤ K := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := hΛ.separated
  obtain ⟨hc0, hc1⟩ := hc
  -- normalize the constants
  set δ := min δ₀ (1 / 2)
  set η := min ε 1
  set c' := min c (δ * η / (2 + η))
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hη : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hc'0 : 0 < c' := lt_min hc0 (by positivity)
  have hc'c : c' ≤ c := min_le_left _ _
  have hc'1 : c' < 1 := hc'c.trans_lt hc1
  have hc'2 : c' * (2 + η) ≤ δ * η := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hc'δ : c' < δ := by nlinarith
  set L := (δ + c') / (δ - c') with hLdef
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hL : L ≤ 1 + η := by
    rw [hLdef, div_le_iff₀ (by linarith)]
    nlinarith
  have hq : (1 - η) * L < 1 := by
    have := mul_le_mul_of_nonneg_left hL (sub_nonneg.2 hη1)
    nlinarith
  set l := Real.log (1 / c') with hldef
  have hl : 0 < l := Real.log_pos (one_lt_one_div hc'0 hc'1)
  -- the bound for finite subsets of `Λ`
  have key : ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ) → ∀ b₀ ∈ F,
      ∑ a ∈ F.erase b₀, HMD.green a b₀ ≤ (1 - η) * l / (1 - (1 - η) * L) := by
    intro F hF b₀ hb₀
    obtain ⟨b, hbF, hmax⟩ := F.exists_max_image
      (fun b ↦ ∑ a ∈ F.erase b, HMD.green a b) ⟨b₀, hb₀⟩
    refine (hmax b₀ hb₀).trans ?_
    set M := ∑ a ∈ F.erase b, HMD.green a b with hMdef
    set S := F.erase b with hSdef
    have hbΛ := hF b hbF
    have hbD := hΛ.subset hbΛ
    have hSΛ : (S : Set ℂ) ⊆ Λ \ {b} := fun a ha ↦ by
      rw [Finset.mem_coe, hSdef, Finset.mem_erase] at ha
      exact ⟨hF a ha.2, ha.1⟩
    have hSD : (S : Set ℂ) ⊆ 𝔻 := fun a ha ↦ hΛ.subset (hSΛ ha).1
    have hsepb : HMD.IsSeparatedSeq (Λ \ {b}) :=
      ⟨sdiff_subset.trans hΛ.subset, δ₀, hδ₀, fun x hx y hy ↦ hsep x hx.1 y hy.1⟩
    -- the harmonic measure condition passes to finitely many smaller bubbles
    obtain ⟨hbc', u, hu, huc, hucirc, hubub, hεu⟩ :=
      exists_outer_solution_ge hsepb hbD hc'0 hc'c hc1 hε (h b hbΛ) hSΛ
    have hηu : η ≤ u b := (min_le_left _ _).trans hεu
    -- the maximum principle
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun a ha ↦
      HMD.green_nonneg (hSD ha) (ball_subset_closedBall hbD)
    set m := l + L * M with hmdef
    have hm0 : 0 ≤ m := add_nonneg hl.le (mul_nonneg hL0 hM0)
    have hUm : M ≤ m * (1 - u b) := by
      refine sum_green_le_mul_one_sub hSD hc'0 hc'1 hu huc hucirc hubub
        (fun z hzD a ha haz ↦ ?_) hbc'
      have haF : a ∈ F := Finset.mem_of_mem_erase ha
      have haD := hSD ha
      have hga : HMD.green a z = l := by rw [HMD.green, haz, hldef, one_div, Real.log_inv]
      rw [← Finset.add_sum_erase S (fun a ↦ HMD.green a z) ha, hga, hmdef]
      gcongr
      have hsubF : S.erase a ⊆ F.erase a :=
        Finset.erase_subset_erase a (Finset.erase_subset b F)
      calc ∑ x ∈ S.erase a, HMD.green x z
          ≤ ∑ x ∈ S.erase a, L * HMD.green x a := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            obtain ⟨hxa, hxS⟩ := Finset.mem_erase.1 hx
            refine green_le_mul_green haD (hSD hxS) hzD hc'δ ?_ haz.le
            exact (min_le_left _ _).trans
              (hsep a (hSΛ ha).1 x (hSΛ hxS).1 (Ne.symm hxa))
        _ = L * ∑ x ∈ S.erase a, HMD.green x a := by rw [Finset.mul_sum]
        _ ≤ L * M := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hmax a haF)) hL0
            exact Finset.sum_le_sum_of_subset_of_nonneg hsubF fun x hx _ ↦
              HMD.green_nonneg (hΛ.subset (hF x (Finset.mem_of_mem_erase hx)))
                (ball_subset_closedBall haD)
    have h4 : M ≤ m * (1 - η) := hUm.trans (mul_le_mul_of_nonneg_left (by linarith) hm0)
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨(1 - η) * l / (1 - (1 - η) * L), fun b hb F hF ↦ ?_⟩
  have hbF : b ∉ F := fun h ↦ (hF b h).2 rfl
  have := key (insert b F) (fun a ha ↦ ?_) b (Finset.mem_insert_self _ _)
  · rwa [Finset.erase_insert hbF] at this
  rcases Finset.mem_insert.1 ha with rfl | ha
  exacts [hb, (hF a ha).1]

/-- **Theorem 3.1** (Garnett, Gehring, Jones). A separated sequence `Λ` is interpolating for `H^∞`
if and only if `inf_{b ∈ Λ} ω(b, ∂𝔻, 𝔻 \ ⋃_{a ≠ b} D(a, c)) > 0` for some `0 < c < 1`. -/
theorem theorem3_1 (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔ ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Λ,
      ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
        (sphere (0 : ℂ) 1) := by
  rw [isInterpolatingHInf_iff_exists_sum_green_le hΛ]
  constructor
  swap
  · rintro ⟨c, hc, ε, hε, h⟩
    exact exists_sum_green_le_of_harmonicMeasure hΛ hc hε h
  rintro ⟨K, hK⟩
  obtain ⟨δ, hδ, hsep⟩ := hΛ.separated
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right _ _
  set c := min (δ / 2) (Real.exp (-(2 * K' + 1)))
  have hc0 : 0 < c := lt_min (half_pos hδ) (Real.exp_pos _)
  have hc1 : c < 1 := (min_le_right _ _).trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have hcδ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hl : 2 * K' + 1 ≤ Real.log (1 / c) := by
    rw [one_div, Real.log_inv, le_neg, Real.log_le_iff_le_exp hc0]
    exact min_le_right _ _
  have hl0 : 0 < Real.log (1 / c) := by linarith
  refine ⟨c, ⟨hc0, hc1⟩, 1 / 2, by norm_num, fun b hb ↦ ?_⟩
  have hbD := hΛ.subset hb
  have hsepb : HMD.IsSeparatedSeq (Λ \ {b}) :=
    ⟨sdiff_subset.trans hΛ.subset, δ, hδ, fun x hx y hy ↦ hsep x hx.1 y hy.1⟩
  have hbc : b ∈ HMD.champagne (Λ \ {b}) fun _ ↦ c :=
    HMD.mem_champagne.2 ⟨hbD, fun a ha ↦ hcδ.trans_le (hsep a ha.1 b hb ha.2)⟩
  have h1 := HMD.one_sub_harmonicMeasure_champagne_le (r := fun _ ↦ c) hsepb hc1
    (fun _ _ ↦ hc0) (fun _ _ ↦ le_rfl) hbc
  have h2 : ∑' a : (Λ \ {b} : Set ℂ), ENNReal.ofReal (HMD.green a b / Real.log (1 / c)) ≤
      ENNReal.ofReal (1 / 2) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ div_nonneg
      (HMD.green_nonneg (hsepb.subset a.property) (ball_subset_closedBall hbD)) hl0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := hK b hb (s.image Subtype.val) fun a ha ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      exact ⟨x.property.1, x.property.2⟩
    rw [Finset.sum_image Subtype.val_injective.injOn] at h3
    rw [← Finset.sum_div, div_le_iff₀ hl0]
    exact h3.trans ((le_max_left K 0).trans (by linarith))
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 (h1.trans h2)
  linarith

end DHM

/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import DensitiesHarmonicMeasure.Defs
public import TauCeti.Topology.Circle.Metric

/-!
# The Beurling–Carleson entropy (M10)

The entropy `κ̂(E)` is, up to a bounded term, the mean of `log 1/d(ζ, E)` on the circle. With the
entropy printed in the paper the Korenblum density of every sequence is infinite.

## Implementation notes

* `exists_neg_circleAverage_log_infDist_le` holds with `C = 0`: the mean of `log (2/d(ζ, E))`, a
  nonnegative function, is estimated arc by arc.
* NOTEBOOK: the paper prints `log (2/π) |I_k|` in the entropy; see
  `densityOfEntropy_entropyPrinted`.
-/

@[expose] public noncomputable section

open Complex Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology

namespace DHM

variable {E : Finset ℂ} {e : ℂ}

/-! ## Points of the unit circle -/

/-- Two arguments of the same point of the circle differ by a multiple of `2π`. -/
theorem exists_eq_add_zsmul_two_pi {a b : ℝ} (h : exp (a * I) = exp (b * I)) :
    ∃ n : ℤ, a = b + n • (2 * π) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h
  exact ⟨n, by simpa using congrArg Complex.im hn⟩

/-- A point of the circle in terms of its argument. -/
theorem exp_arg_mul_I {z : ℂ} (hz : ‖z‖ = 1) : exp (arg z * I) = z := by
  simpa [hz] using norm_mul_exp_arg_mul_I z

/-! ## The arcs of the complement of a finite set -/

/-- The defining set of `arcLength` is finite. -/
private theorem finite_arcSet (he0 : e ≠ 0) :
    {θ : ℝ | 0 < θ ∧ θ ≤ 2 * π ∧ e * exp (θ * I) ∈ E}.Finite := by
  have hinj : InjOn (fun θ : ℝ ↦ e * exp (θ * I)) (Ioc 0 (2 * π)) := by
    intro a ha b hb h
    refine eq_of_circleMap_eq (c := 0) one_ne_zero (abs_lt.2 ⟨?_, ?_⟩)
      (by simpa [circleMap_zero] using mul_left_cancel₀ he0 h)
    · linarith [ha.1, hb.2]
    · linarith [ha.2, hb.1]
  refine Set.Finite.of_finite_image (f := fun θ : ℝ ↦ e * exp (θ * I))
    (E.finite_toSet.subset ?_) (hinj.mono fun _ h ↦ show _ ∈ Ioc _ _ from ⟨h.1, h.2.1⟩)
  rintro _ ⟨θ, h, rfl⟩
  exact h.2.2

/-- `θ ↦ e^{iθ}` is `2π`-periodic on the real line. -/
private theorem periodic_exp_ofReal_mul_I :
    Function.Periodic (fun t : ℝ ↦ exp (t * I)) (2 * π) := fun t ↦ by
  push_cast
  exact exp_mul_I_periodic t

/-- The properties of `arcLength`: it is the least `θ ∈ (0, 2π]` with `e e^{iθ} ∈ E`. -/
private theorem arcLength_spec (he0 : e ≠ 0) (he : e ∈ E) :
    (0 < arcLength E e ∧ arcLength E e ≤ 2 * π ∧ e * exp (arcLength E e * I) ∈ E) ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 2 * π → e * exp (θ * I) ∈ E → arcLength E e ≤ θ := by
  have hne : {θ : ℝ | 0 < θ ∧ θ ≤ 2 * π ∧ e * exp (θ * I) ∈ E}.Nonempty := by
    refine ⟨2 * π, two_pi_pos, le_rfl, ?_⟩
    simpa [exp_two_pi_mul_I] using he
  have hfin := finite_arcSet (E := E) he0
  exact ⟨hne.csInf_mem hfin, fun θ h0 h1 h2 ↦ csInf_le hfin.bddBelow ⟨h0, h1, h2⟩⟩

/-- A point of the circle is not zero. -/
private theorem ne_zero_of_mem (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) : e ≠ 0 :=
  ne_zero_of_mem_unit_sphere (⟨e, hE he⟩ : sphere (0 : ℂ) 1)

/-- The length of an arc is in `(0, 2π]`. -/
theorem arcLength_mem (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) :
    0 < arcLength E e ∧ arcLength E e ≤ 2 * π := by
  have h := (arcLength_spec (ne_zero_of_mem hE he) he).1
  exact ⟨h.1, h.2.1⟩

/-- The arcs that start at the points of `E` cover the circle. -/
theorem exists_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ e ∈ E, ∃ θ : ℝ, 0 ≤ θ ∧ θ < arcLength E e ∧ ζ = e * exp (θ * I) := by
  have hnorm : ∀ e ∈ E, ‖e‖ = 1 := fun e he ↦ mem_sphere_zero_iff_norm.1 (hE he)
  set t : ℂ → ℝ := fun e ↦ toIcoMod two_pi_pos 0 (arg (ζ / e)) with ht
  have hper : ∀ x : ℝ, exp (toIcoMod two_pi_pos 0 x * I) = exp (x * I) := fun x ↦ by
    rw [toIcoMod]
    exact periodic_exp_ofReal_mul_I.sub_zsmul_eq _
  have hζt : ∀ e ∈ E, ζ = e * exp (t e * I) := fun e he ↦ by
    have h1 : ‖ζ / e‖ = 1 := by
      rw [norm_div, mem_sphere_zero_iff_norm.1 hζ, hnorm e he, div_one]
    rw [ht, hper, exp_arg_mul_I h1, mul_div_cancel₀ _ (ne_zero_of_mem hE he)]
  have htmem : ∀ e, t e ∈ Ico 0 (2 * π) := fun e ↦ by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 (arg (ζ / e))
  obtain ⟨e, he, hmin⟩ := E.exists_min_image t hne
  refine ⟨e, he, t e, (htmem e).1, ?_, hζt e he⟩
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨⟨hℓ0, -, hℓE⟩, -⟩ := arcLength_spec (ne_zero_of_mem hE he) he
  set e' := e * exp (arcLength E e * I) with he'
  have h1 : exp ((t e - arcLength E e : ℝ) * I) = ζ / e' := by
    rw [eq_div_iff (ne_zero_of_mem hE hℓE), he', mul_left_comm, ← Complex.exp_add]
    conv_rhs => rw [hζt e he]
    push_cast
    ring_nf
  have h2 : t e' = t e - arcLength E e := by
    have h3 : exp (arg (ζ / e') * I) = exp ((t e - arcLength E e : ℝ) * I) := by
      rw [← h1, exp_arg_mul_I (norm_exp_ofReal_mul_I _)]
    obtain ⟨n, hn⟩ := exists_eq_add_zsmul_two_pi h3
    change toIcoMod two_pi_pos 0 (arg (ζ / e')) = _
    rw [hn, toIcoMod_add_zsmul, toIcoMod_eq_self, zero_add]
    exact ⟨sub_nonneg.2 hle, by linarith [(htmem e).2]⟩
  have := hmin e' hℓE
  linarith

/-- On the arc that starts at `e` the distance to `E` is at least `2/π` times the distance, along
the arc, to its nearest endpoint. -/
theorem le_infDist_of_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ arcLength E e) :
    2 / π * min θ (arcLength E e - θ) ≤ infDist (e * exp (θ * I)) E := by
  have he0 := ne_zero_of_mem hE he
  obtain ⟨⟨hℓ0, hℓ2, -⟩, hℓmin⟩ := arcLength_spec he0 he
  set ℓ := arcLength E e
  set m := min θ (ℓ - θ)
  have hm0 : 0 ≤ m := le_min h0 (sub_nonneg.2 h1)
  have hmθ : m ≤ θ := min_le_left _ _
  have hmℓ : m ≤ ℓ - θ := min_le_right _ _
  have : m ≤ π := by linarith
  refine (le_infDist ⟨e, he⟩).2 fun e' he' ↦ ?_
  have hnorm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 (hE he)
  set α := toIocMod two_pi_pos 0 (arg (e' / e)) with hα
  have hαmem : α ∈ Ioc 0 (2 * π) := by
    simpa using toIocMod_mem_Ioc two_pi_pos 0 (arg (e' / e))
  have he'α : e' = e * exp (α * I) := by
    have h2 : ‖e' / e‖ = 1 := by
      rw [norm_div, mem_sphere_zero_iff_norm.1 (hE he'), hnorm, div_one]
    have h4 : exp (α * I) = exp (arg (e' / e) * I) := by
      rw [hα, toIocMod]
      exact periodic_exp_ofReal_mul_I.sub_zsmul_eq _
    rw [h4, exp_arg_mul_I h2, mul_div_cancel₀ _ he0]
  have hℓα : ℓ ≤ α := hℓmin α hαmem.1 hαmem.2 (he'α ▸ he')
  have hdist : dist (e * exp (θ * I)) e' = 2 * |Real.sin ((α - θ) / 2)| := by
    have h5 := TauCeti.dist_circleMap_eq_two_mul_abs_sin 0 1 α θ
    simp only [circleMap_zero, ofReal_one, one_mul, abs_one, mul_one] at h5
    rw [he'α, ← h5, dist_comm, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hnorm, one_mul]
  rw [hdist]
  set y := (α - θ) / 2 with hy
  have hy1 : m / 2 ≤ y := by rw [hy]; linarith
  have hy2 : y ≤ π - m / 2 := by rw [hy]; linarith [hαmem.2]
  have hsin : Real.sin (m / 2) ≤ Real.sin y := by
    rcases le_total y (π / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h hy1
    · rw [← Real.sin_pi_sub y]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
  have hj : 2 / π * (m / 2) ≤ Real.sin (m / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have := le_abs_self (Real.sin y)
  linarith

/-! ## The entropy and the mean of `log 1/d(ζ, E)` -/

/-- The entropy is nonnegative. -/
theorem entropy_nonneg (hE : (E : Set ℂ) ⊆ sphere 0 1) : 0 ≤ entropy E := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  obtain ⟨h0, h2⟩ := arcLength_mem hE he
  have h1 : 0 ≤ Real.log (2 * π / arcLength E e) := Real.log_nonneg ((one_le_div h0).2 h2)
  positivity

/-- `log d(ζ, E)` is integrable on the circle. -/
theorem circleIntegrable_log_infDist (E : Finset ℂ) :
    CircleIntegrable (fun ζ ↦ Real.log (infDist ζ E)) 0 1 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp [CircleIntegrable]
  have hi : ∀ e : ℂ, CircleIntegrable (fun ζ ↦ Real.log ‖ζ - e‖) 0 1 := fun e ↦
    MeromorphicOn.circleIntegrable_log_norm (f := fun z ↦ z - e) (by fun_prop)
  have hsum : CircleIntegrable (fun ζ ↦ Real.log 2 + ∑ e ∈ E, |Real.log ‖ζ - e‖|) 0 1 := by
    have h := (circleIntegrable_const (Real.log 2) (0 : ℂ) 1).add
      (CircleIntegrable.sum E fun e _ ↦ (hi e).abs)
    refine h.congr ?_
    exact fun θ _ ↦ by simp
  refine IntervalIntegrable.mono_fun hsum ?_ (Eventually.of_forall fun θ ↦ ?_)
  · exact (Real.measurable_log.comp
      ((continuous_infDist_pt _).comp (continuous_circleMap 0 1)).measurable).aestronglyMeasurable
  · obtain ⟨e, he, hd⟩ := E.finite_toSet.isCompact.exists_infDist_eq_dist hne (circleMap 0 1 θ)
    simp only [hd, dist_eq_norm, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    have h1 := Finset.single_le_sum (f := fun e ↦ |Real.log ‖circleMap 0 1 θ - e‖|)
      (fun _ _ ↦ abs_nonneg _) he
    have h3 := Real.log_nonneg one_le_two
    linarith

/-- `∫_0^ℓ log (π / min t (ℓ - t)) dt = ℓ (log (2π/ℓ) + 1)`. -/
private theorem integral_log_pi_div_min {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IntervalIntegrable (fun t ↦ Real.log (π / min t (ℓ - t))) volume 0 ℓ ∧
      ∫ t in (0 : ℝ)..ℓ, Real.log (π / min t (ℓ - t)) = ℓ * (Real.log (2 * π / ℓ) + 1) := by
  set k : ℝ → ℝ := fun t ↦ Real.log (π / min t (ℓ - t)) with hk
  have h2 : 0 ≤ ℓ / 2 := by linarith
  have heq : EqOn (fun t ↦ Real.log π - Real.log t) k (uIoc 0 (ℓ / 2)) := by
    intro t ht
    rw [uIoc_of_le h2] at ht
    simp only [hk]
    rw [min_eq_left (by linarith [ht.2]), Real.log_div Real.pi_ne_zero ht.1.ne']
  have hint : IntervalIntegrable (fun t ↦ Real.log π - Real.log t) volume 0 (ℓ / 2) :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log'
  have hk1 : IntervalIntegrable k volume 0 (ℓ / 2) := hint.congr heq
  have hsymm : (fun t ↦ k (ℓ - t)) = k := by
    ext t
    simp only [hk, sub_sub_cancel, min_comm]
  have hk2 : IntervalIntegrable k volume (ℓ / 2) ℓ := by
    have := (hk1.comp_sub_left ℓ).symm
    rwa [hsymm, sub_zero, sub_half] at this
  have hv : ∫ t in (0 : ℝ)..ℓ / 2, k t = ℓ / 2 * (Real.log (2 * π / ℓ) + 1) := by
    rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ heq ht),
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log,
      Real.log_div (by positivity) hℓ.ne', Real.log_mul two_ne_zero Real.pi_ne_zero,
      Real.log_div hℓ.ne' two_ne_zero, smul_eq_mul]
    ring
  have hv2 : ∫ t in ℓ / 2..ℓ, k t = ℓ / 2 * (Real.log (2 * π / ℓ) + 1) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := ℓ / 2) k ℓ
    rw [hsymm, sub_zero, sub_half] at this
    rw [← this, hv]
  refine ⟨hk1.trans hk2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hk1 hk2, hv, hv2]
  ring

/-- `2/d(ζ, E) ≥ 1` on the circle, up to the convention `2/0 = 0`. -/
private theorem log_two_div_infDist_nonneg (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty)
    (θ : ℝ) : 0 ≤ Real.log (2 / infDist (circleMap 0 1 θ) E) := by
  rcases (infDist_nonneg (x := circleMap 0 1 θ) (s := (E : Set ℂ))).eq_or_lt with h | h
  · simp [← h]
  refine Real.log_nonneg ((one_le_div h).2 ?_)
  obtain ⟨e, he⟩ := hne
  refine (infDist_le_dist_of_mem (Finset.mem_coe.2 he)).trans ?_
  rw [dist_eq_norm]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [mem_sphere_zero_iff_norm.1 (hE he), norm_circleMap_zero]
  norm_num

/-- The integral of a periodic function over a period is at most the sum of its integrals over the
arcs that start at the points of `E`. -/
private theorem setLIntegral_le_sum_arcs (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty)
    {g : ℝ → ℝ≥0∞} (hgm : Measurable g) (hgper : Function.Periodic g (2 * π)) :
    ∫⁻ θ in Ioc 0 (2 * π), g θ ≤ ∑ e ∈ E, ∫⁻ t in Ioo 0 (arcLength E e), g (arg e + t) := by
  -- the pieces of `g` on the arcs
  set h : ℂ → ℝ → ℝ≥0∞ := fun e θ ↦
    if toIcoMod two_pi_pos (arg e) θ < arg e + arcLength E e then g θ else 0 with hh
  have hhm : ∀ e, Measurable (h e) := fun e ↦ by
    refine Measurable.ite (measurableSet_lt ?_ measurable_const) hgm measurable_const
    rw [show toIcoMod two_pi_pos (arg e) =
        fun θ ↦ arg e + Int.fract ((θ - arg e) / (2 * π)) * (2 * π) from
      funext fun θ ↦ toIcoMod_eq_add_fract_mul two_pi_pos (arg e) θ]
    fun_prop
  have hcover : ∀ θ, g θ ≤ ∑ e ∈ E, h e θ := by
    intro θ
    obtain ⟨e, he, t, ht0, ht1, heq⟩ :=
      exists_mem_arc hE hne (circleMap_mem_sphere 0 zero_le_one θ)
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) he)
    have h1 : exp (θ * I) = exp ((arg e + t : ℝ) * I) := by
      rw [circleMap_zero, ofReal_one, one_mul] at heq
      rw [heq, ofReal_add, add_mul, Complex.exp_add,
        exp_arg_mul_I (mem_sphere_zero_iff_norm.1 (hE he))]
    obtain ⟨n, h3⟩ := exists_eq_add_zsmul_two_pi h1
    have h4 : toIcoMod two_pi_pos (arg e) θ = arg e + t := by
      rw [h3, toIcoMod_add_zsmul, toIcoMod_eq_self]
      exact ⟨by linarith, by linarith [(arcLength_mem hE he).2]⟩
    simp only [hh, h4]
    rw [ite_eq_left (by linarith)]
  refine (lintegral_mono hcover).trans ?_
  rw [lintegral_finsetSum E fun e _ ↦ hhm e]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  set ℓ := arcLength E e with hℓ
  set a := arg e with ha
  have hper : Function.Periodic (h e) (2 * π) := fun θ ↦ by
    simp only [hh, toIcoMod_add_right, hgper θ]
  have hshift : ∫⁻ θ in Ioc 0 (2 * π), h e θ = ∫⁻ θ in Ioc a (a + 2 * π), h e θ := by
    have h1 := isAddFundamentalDomain_Ioc two_pi_pos 0
    rw [zero_add] at h1
    refine h1.setLIntegral_eq (isAddFundamentalDomain_Ioc two_pi_pos a) (h e) fun c x ↦ ?_
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 c.property
    rw [AddSubgroup.vadd_def, vadd_eq_add, ← hn, add_comm]
    exact hper.zsmul n x
  have harc : ∫⁻ θ in Ioc a (a + 2 * π), h e θ ≤ ∫⁻ θ in Ioo a (a + ℓ), g θ := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    refine (setLIntegral_mono' measurableSet_Ioo (g := (Ioo a (a + ℓ)).indicator g)
      fun θ hθ ↦ ?_).trans ((setLIntegral_le_lintegral _ _).trans
        (lintegral_indicator measurableSet_Ioo _).le)
    have h1 : toIcoMod two_pi_pos a θ = θ :=
      (toIcoMod_eq_self two_pi_pos).2 ⟨hθ.1.le, hθ.2⟩
    simp only [hh, ← ha, ← hℓ, h1]
    split_ifs with hlt
    · rw [indicator_of_mem (show θ ∈ Ioo a (a + ℓ) from ⟨hθ.1, hlt⟩)]
    · exact zero_le
  have htrans : ∫⁻ θ in Ioo a (a + ℓ), g θ = ∫⁻ t in Ioo 0 ℓ, g (a + t) := by
    have h1 := (measurePreserving_add_left volume a).setLIntegral_comp_preimage
      (measurableSet_Ioo (a := a) (b := a + ℓ)) hgm
    rw [preimage_const_add_Ioo, sub_self, add_sub_cancel_left] at h1
    exact h1.symm
  exact hshift.le.trans (harc.trans htrans.le)

/-- The integral of `log (2/d(ζ, E))` over the arc that starts at `e`. -/
private theorem setLIntegral_arc_le (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) :
    ∫⁻ t in Ioo 0 (arcLength E e),
        ENNReal.ofReal (Real.log (2 / infDist (circleMap 0 1 (arg e + t)) E)) ≤
      ENNReal.ofReal (arcLength E e * (Real.log (2 * π / arcLength E e) + 1)) := by
  obtain ⟨hℓ0, hℓ2⟩ := arcLength_mem hE he
  set ℓ := arcLength E e with hℓ
  obtain ⟨hki, hkv⟩ := integral_log_pi_div_min hℓ0
  have hk0 : ∀ t ∈ Ioo 0 ℓ, 0 < min t (ℓ - t) ∧ min t (ℓ - t) ≤ π := fun t ht ↦ by
    refine ⟨lt_min ht.1 (sub_pos.2 ht.2), ?_⟩
    have h1 := min_le_left t (ℓ - t)
    have h2 := min_le_right t (ℓ - t)
    linarith
  have hbound : ∫⁻ t in Ioo 0 ℓ,
      ENNReal.ofReal (Real.log (2 / infDist (circleMap 0 1 (arg e + t)) E)) ≤
      ∫⁻ t in Ioo 0 ℓ, ENNReal.ofReal (Real.log (π / min t (ℓ - t))) := by
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
    have hcm : circleMap 0 1 (arg e + t) = e * exp (t * I) := by
      rw [circleMap_zero, ofReal_one, one_mul, ofReal_add, add_mul, Complex.exp_add,
        exp_arg_mul_I (mem_sphere_zero_iff_norm.1 (hE he))]
    have hd := le_infDist_of_mem_arc hE he ht.1.le ht.2.le
    rw [← hℓ, ← hcm] at hd
    obtain ⟨hm0, -⟩ := hk0 t ht
    have hpos : 0 < 2 / π * min t (ℓ - t) := mul_pos (by positivity) hm0
    refine Real.log_le_log (div_pos two_pos (hpos.trans_le hd)) ?_
    refine (div_le_div_of_nonneg_left zero_le_two hpos hd).trans_eq ?_
    field_simp
  have hval : ∫⁻ t in Ioo 0 ℓ, ENNReal.ofReal (Real.log (π / min t (ℓ - t)))
      = ENNReal.ofReal (ℓ * (Real.log (2 * π / ℓ) + 1)) := by
    rw [← hkv, intervalIntegral.integral_of_le hℓ0.le, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal]
    · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ0.le).1 hki)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
      obtain ⟨hm0, hmπ⟩ := hk0 t ht
      exact Real.log_nonneg ((one_le_div hm0).2 hmπ)
  exact hbound.trans hval.le

/-- The mean of `log 1/d(ζ, E)` on the circle is at most `κ̂(E) + C`. -/
theorem exists_neg_circleAverage_log_infDist_le :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      -circleAverage (fun ζ ↦ Real.log (infDist ζ E)) 0 1 ≤ entropy E + C := by
  refine ⟨0, fun E hne hE ↦ ?_⟩
  rw [add_zero]
  set F : ℝ → ℝ := fun θ ↦ Real.log (2 / infDist (circleMap 0 1 θ) E) with hF
  have hFm : Measurable F := Real.measurable_log.comp (measurable_const.div
    ((continuous_infDist_pt _).comp (continuous_circleMap 0 1)).measurable)
  have hterm : ∀ e ∈ E, 0 ≤ arcLength E e * (Real.log (2 * π / arcLength E e) + 1) := by
    intro e he
    obtain ⟨h0, h2⟩ := arcLength_mem hE he
    have h1 : 0 ≤ Real.log (2 * π / arcLength E e) := Real.log_nonneg ((one_le_div h0).2 h2)
    positivity
  have htotal : ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (F θ) ≤
      ENNReal.ofReal (2 * π * entropy E) := by
    refine (setLIntegral_le_sum_arcs hE hne hFm.ennreal_ofReal fun θ ↦ ?_).trans
      ((Finset.sum_le_sum fun e he ↦ setLIntegral_arc_le hE he).trans_eq ?_)
    · simp only [hF, periodic_circleMap 0 1 θ]
    · rw [← ENNReal.ofReal_sum_of_nonneg hterm, entropy, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      field_simp
  have hFae : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * π))] F :=
    Eventually.of_forall (log_two_div_infDist_nonneg hE hne)
  have hFint : IntegrableOn F (Ioc 0 (2 * π)) :=
    ⟨hFm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hFae).2 (htotal.trans_lt ENNReal.ofReal_lt_top)⟩
  have hFI : ∫ θ in (0 : ℝ)..2 * π, F θ ≤ 2 * π * entropy E := by
    rw [intervalIntegral.integral_of_le two_pi_pos.le,
      integral_eq_lintegral_of_nonneg_ae hFae hFm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg two_pi_pos.le (entropy_nonneg hE)) htotal
  have hle : -∫ θ in (0 : ℝ)..2 * π, Real.log (infDist (circleMap 0 1 θ) E) ≤
      ∫ θ in (0 : ℝ)..2 * π, F θ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on two_pi_pos.le
      (circleIntegrable_log_infDist E).neg
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).2 hFint) fun θ _ ↦ ?_
    rcases (infDist_nonneg (x := circleMap 0 1 θ) (s := (E : Set ℂ))).eq_or_lt with h | h
    · simp [hF, ← h]
    simp only [hF, Real.log_div two_ne_zero h.ne']
    linarith [Real.log_nonneg one_le_two]
  rw [circleAverage_def, smul_eq_mul, ← mul_neg, inv_mul_le_iff₀ two_pi_pos]
  exact hle.trans hFI

/-! ## The printed entropy -/

/-- The printed entropy of the `N`-th roots of unity is `log (4/N) + 1`. -/
theorem exists_entropyPrinted_eq {N : ℕ} (hN : 0 < N) :
    ∃ E : Finset ℂ, E.Nonempty ∧ (E : Set ℂ) ⊆ sphere 0 1 ∧
      entropyPrinted E = Real.log (4 / N) + 1 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  set F := Polynomial.nthRootsFinset N (1 : ℂ)
  have hmem : ∀ z : ℂ, z ∈ F ↔ z ^ N = 1 := fun z ↦ Polynomial.mem_nthRootsFinset hN 1
  have hsub : (F : Set ℂ) ⊆ sphere 0 1 := fun z hz ↦
    mem_sphere_zero_iff_norm.2 (norm_eq_one_of_pow_eq_one ((hmem z).1 hz) hN.ne')
  have hcard : F.card = N := hζ.card_nthRootsFinset
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hlen : ∀ e ∈ F, arcLength F e = 2 * π / N := by
    intro e he
    have hset : ∀ θ : ℝ, e * exp (θ * I) ∈ F ↔ ∃ n : ℤ, θ * N = n * (2 * π) := by
      intro θ
      rw [hmem, mul_pow, (hmem e).1 he, one_mul, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      refine exists_congr fun n ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg Complex.im h
        simpa [mul_comm] using this
      · have h' := congrArg (fun x : ℝ ↦ (x : ℂ) * I) h
        push_cast at h'
        linear_combination h'
    have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
    refine IsLeast.csInf_eq ⟨⟨by positivity, div_le_self two_pi_pos.le h1, (hset _).2 ⟨1, ?_⟩⟩, ?_⟩
    · rw [div_mul_cancel₀ _ hN'.ne', Int.cast_one, one_mul]
    · rintro θ ⟨h0, -, h⟩
      obtain ⟨n, hn⟩ := (hset θ).1 h
      have h2 : (0 : ℝ) < n := by
        have : (0 : ℝ) < n * (2 * π) := hn ▸ mul_pos h0 hN'
        exact pos_of_mul_pos_left this two_pi_pos.le
      have h3 : (1 : ℝ) ≤ n := by
        have : 0 < n := by exact_mod_cast h2
        exact_mod_cast (by lia : 1 ≤ n)
      rw [div_le_iff₀ hN', hn]
      exact le_mul_of_one_le_left two_pi_pos.le h3
  refine ⟨F, Finset.card_pos.1 (hcard ▸ hN), hsub, ?_⟩
  rw [entropyPrinted, Finset.sum_congr rfl fun e he ↦ by rw [hlen e he], Finset.sum_const, hcard,
    nsmul_eq_mul]
  have h4 : 2 / π * (2 * π / N) = 4 / N := by field_simp; ring
  rw [h4]
  field_simp

/-- With the printed entropy the density of every sequence, even of the empty one, is infinite; so
Theorem 2.5 fails. -/
theorem densityOfEntropy_entropyPrinted (Λ : Set ℂ) : densityOfEntropy entropyPrinted Λ = ∞ := by
  simp only [densityOfEntropy, iInf_eq_top]
  rintro A hA ⟨C, hC⟩
  exfalso
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * Real.exp (C / A + 1))
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨E, hne, hE, hent⟩ := exists_entropyPrinted_eq (Nat.cast_pos.1 hN')
  have h1 := (hC E hne hE).2
  have h2 : C / A + 1 < Real.log (N / 4) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  have h3 : Real.log (4 / N) = -Real.log (N / 4) := by rw [← Real.log_inv, inv_div]
  have h4 : C < A * (Real.log (N / 4) - 1) := by
    rw [mul_comm, ← div_lt_iff₀ hA]
    linarith
  rw [hent, h3] at h1
  linarith [ENNReal.toReal_nonneg (a := blaschkeSum Λ E)]

end DHM

# M10 — The Beurling–Carleson entropy (`Entropy.lean`)

**Paper**: p. 71. **Depends on**: `Defs`. **Used by**: M11.

`E ⊂ 𝕋` finite; `ℓ_e = arcLength E e` is the length of the arc from `e` counterclockwise to the next point of `E`.

## 1. The arcs
```lean
theorem arcLength_mem (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) :
    0 < arcLength E e ∧ arcLength E e ≤ 2 * π

/-- The arcs that start at the points of `E` cover the circle. -/
theorem exists_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ e ∈ E, ∃ θ : ℝ, 0 ≤ θ ∧ θ < arcLength E e ∧ ζ = e * exp (θ * I)

/-- On the arc that starts at `e` the distance to `E` is at least `2/π` times the distance, along
the arc, to its nearest endpoint. -/
theorem le_infDist_of_mem_arc (hE : (E : Set ℂ) ⊆ sphere 0 1) (he : e ∈ E) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ arcLength E e) :
    2 / π * min θ (arcLength E e - θ) ≤ infDist (e * exp (θ * I)) E

theorem entropy_nonneg (hE : (E : Set ℂ) ⊆ sphere 0 1) : 0 ≤ entropy E
```
* `arcLength_mem`: the set `T_e = {θ ∈ (0, 2π] : e e^{iθ} ∈ E}` contains `2π`, and it is finite, because `θ ↦ e e^{iθ}` is injective on `(0, 2π]` and `E` is finite. So `ℓ_e = min T_e ∈ (0, 2π]`, and `e e^{iℓ_e} ∈ E` (`Set.Finite.csInf_mem`; a private lemma), and no `θ ∈ (0, ℓ_e)` is in `T_e`.
* `exists_mem_arc`: let `ζ ∈ 𝕋`; for `e ∈ E` let `θ_e ∈ [0, 2π)` with `ζ = e e^{iθ_e}`. Choose `e` with `θ_e` minimal (`Finset.exists_min_image`). If `ℓ_e ≤ θ_e`, then `e' = e e^{iℓ_e} ∈ E` and `ζ = e' e^{i(θ_e - ℓ_e)}`, `θ_{e'} = θ_e - ℓ_e < θ_e`, contradiction.
* `le_infDist_of_mem_arc`: let `m = min(θ, ℓ_e - θ) ∈ [0, π]`, `ζ = e e^{iθ}`, `e' ∈ E`, `e' = e e^{iα}` with `α ∈ (0, 2π]`; then `α ≥ ℓ_e`. `|ζ - e'| = 2|sin((α - θ)/2)|`, with `α - θ ∈ [ℓ_e - θ, 2π - θ] ⊆ [m, 2π - m]`. So `(α-θ)/2 ∈ [m/2, π - m/2]` and `|ζ - e'| ≥ 2 sin(m/2) ≥ (2/π) m`
  (`Real.mul_le_sin`: `2/π·x ≤ sin x` on `[0, π/2]`). Then `le_infDist`.
* `entropy_nonneg`: each term is `(ℓ/2π)(log(2π/ℓ) + 1)` with `0 < ℓ ≤ 2π`.

## 2. The mean of `log 1/d(ζ, E)`
```lean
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

/-- The mean of `log 1/d(ζ, E)` on the circle is at most `κ̂(E) + C`. -/
theorem exists_neg_circleAverage_log_infDist_le :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      -circleAverage (fun ζ ↦ Real.log (infDist ζ E)) 0 1 ≤ entropy E + C
```
* *Integrability* (already proved in the file, by rv2): `log d(ζ, E) = min_e log|ζ - e|` for `ζ ∉ E`, a finite minimum of circle integrable functions (`circleIntegrable_log_norm_meromorphicOn` or the lemma for `log ‖· - a‖`), equality off the finite set `E`. (Alternatively `|log d(ζ,E)| ≤ log 2 + ∑_e |log|ζ - e||`, and measurability.)
* *Bound*: `F(ζ) = log(2/d(ζ, E)) ≥ 0` on `𝕋`. By `exists_mem_arc`, `[0, 2π)`, seen as the circle, is covered by the arcs, so (in `∫⁻`, countable subadditivity, or as an inequality of integrals of nonnegative functions) `∫_𝕋 F |dζ| ≤ ∑_{e∈E}∫_0^{ℓ_e}F(e e^{iθ})dθ`. By section 1
  `F(e e^{iθ}) ≤ log(π/min(θ, ℓ_e - θ))`, and `∫_0^{ℓ}log(π/min(θ, ℓ-θ))dθ = 2∫_0^{ℓ/2}log(π/θ)dθ = ℓ(log(2π/ℓ) + 1)`. So `(1/2π)∫F ≤ κ̂(E)`, and `-avg log d = avg F - log 2 ≤ κ̂(E) - log 2`. So `C = -log 2`, or any `C ≥ 0`, works.
  *Lean*: change of variables: the arc `{e e^{iθ}}` is `circleMap 0 1` on `[arg e, arg e + ℓ)`; use the periodicity (`Function.Periodic.intervalIntegral_add_eq`) of `θ ↦ F(circleMap 0 1 θ)`; it is convenient to work on `AddCircle (2π)` or with the measure `volume.restrict (Ioc 0 (2π))` and lower integrals
  of `g(θ) = ofReal F(e^{iθ})`, `2π`-periodic: `∫⁻_{(0,2π]} g ≤ ∑_e ∫⁻_{[arg e, arg e + ℓ_e)} g`, because each `θ ∈ (0, 2π]` has a translate by a multiple of `2π` in some `[arg e, arg e + ℓ_e)`; write `∫⁻_{[α, α+2π)} g·1_{arc}`. For each `e` the function `θ ↦ g(θ)·1[e^{iθ} ∈ arc_e]` is `2π`-periodic, so its lower integrals over `(0,2π]` and `(α_e, α_e+2π]` are equal (`isAddFundamentalDomain_Ioc`); on the second interval the arc is `(α_e, α_e+ℓ_e)` up to endpoints. The bound of `F` is needed for `0 < θ < ℓ_e` only. `∫log`: `integral_log`.

## 3. The printed entropy
```lean
/-- The printed entropy of the `N`-th roots of unity is `log (4/N) + 1`. -/
theorem exists_entropyPrinted_eq {N : ℕ} (hN : 0 < N) :
    ∃ E : Finset ℂ, E.Nonempty ∧ (E : Set ℂ) ⊆ sphere 0 1 ∧
      entropyPrinted E = Real.log (4 / N) + 1

/-- With the printed entropy the density of every sequence, even of the empty one, is infinite; so
Theorem 2.5 fails. -/
theorem densityOfEntropy_entropyPrinted (Λ : Set ℂ) : densityOfEntropy entropyPrinted Λ = ∞
```
* `E` = the `N`-th roots of unity (`Polynomial.nthRootsFinset`/`Finset.image` of `k ↦ e^{2πik/N}`), `ℓ_e = 2π/N` for all `e`; `N` terms: `N·(1/N)(log((2/π)(2π/N)) + 1) = log(4/N) + 1`.
* If some `A > 0` were admissible with the constant `C`, then for all `N` `-A(log(4/N) + 1) ≤ σ - Aκ(E_N) ≤ C`, but `-A(log(4/N)+1) → +∞`. So the infimum is over the empty set and equals `∞`. In particular `D_K(∅) = ∞ > τ`, and Theorem 2.5 would say that `∅` is a uniqueness set.

## Implementation notes
* `exists_neg_circleAverage_log_infDist_le` holds with `C = 0`. The covering by arcs is `setLIntegral_le_sum_arcs`, stated for any periodic function; the integral over one arc is `setLIntegral_arc_le`.
* `exists_eq_add_zsmul_two_pi` and `exp_arg_mul_I` (arguments of points of the circle) are public, because M11 uses them. The chord length is Tau Ceti's `dist_circleMap_eq_two_mul_abs_sin`.

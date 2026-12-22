# M12 — Theorem 3.1 (`GarnettGehringJones.lean`)

**Paper**: Theorem 3.1, p. 74 (quoted from Garnett, Gehring and Jones). **Depends on**: `HMD` (`Disc`, `HarmonicMeasure`, `Champagne`), `CI` (`Duality`: Carleson's theorem in the half-plane), Tau Ceti `PDE.Harnack.Planar`. **Used by**: no other module.

`g(a, z) = green a z = log 1/ρ(a,z)`. The disks `D(a,c)` are closed (`HMD.pdisk`), so that the domains are open.

## 1. Carleson's theorem in the disk
```lean
/-- **Carleson's interpolation theorem** in the disk, with sums of Green functions: a separated `Λ`
is interpolating for `H^∞` if and only if the sums `∑_{a ≠ b} log 1/ρ(a, b)` are bounded. -/
theorem isInterpolatingHInf_iff_exists_sum_green_le (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔
      ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) → ∑ a ∈ F, HMD.green a b ≤ K
```
*Transport*: `κ(w) = i(1+w)/(1-w)` maps `𝔻` onto the upper half-plane, with inverse `(z-i)/(z+i)`, and `CI.pdist (κ w) (κ w') = HMD.rho w w'` (a computation). Let `Z : Λ → ℂ`, `Z a = κ(a)`; `Λ` is countable (`HMD.IsSeparatedSeq.countable`), `Z` injective, `CI.IsSequence Z`. Composition with `κ` and `κ^{-1}` gives
`IsInterpolatingHInf Λ ↔ CI.IsInterpolating Z` (extend a datum on `Λ` by `0` to `ℂ`). By `CI.isInterpolating_iff_carlesonDelta_pos`, this is `0 < ⨅_a ofReal(∏'_{b≠a}ρ(a,b))`.
*Products and sums*: numbers `ρ ∈ (0,1)`: `∏'_{b≠a}ρ(a,b)` is the infimum of the finite products (`CI.hasProd_blaschkeAt`, `CI.blaschkeAt_le_prod` for (⟹), `ge_of_tendsto'` with `hasProd_blaschkeAt` for (⟸); for `κ`: `TauCeti.bijOn_I_mul_one_add_div_one_sub_ball`, `TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet` in `UpperHalfPlane.Cayley`). (⟹) If `∏' ≥ δ > 0` for all `a`, then each finite product is `≥ δ`, so `∑_F g ≤ log 1/δ =: K`. (⟸) If the finite sums are `≤ K`, the
finite products are `≥ e^{-K}`, and so is `∏'`. (`δ > 0` real with `ofReal δ ≤ carlesonDelta Z`; for `Λ = ∅` the infimum is `∞`; fine.)

## 2. Points outside the domain (already proved in the file, by rv2)
```lean
/-- For a point `z` of the disk outside a Dirichlet domain `Ω ⊆ 𝔻`, the harmonic measure of
the circle is `0`, by the conventions of the definition. -/
theorem harmonicMeasure_sphere_eq_zero_of_notMem {Ω : Set ℂ} (hΩ𝔻 : Ω ⊆ 𝔻)
    (hD : HMD.IsDirichletDomain Ω) {z : ℂ} (hz : z ∈ 𝔻) (hzΩ : z ∉ Ω) :
    (HMD.harmonicMeasure Ω z).real (sphere (0 : ℂ) 1) = 0 := by
  classical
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
```
If no measure represents `z`, the definition gives the measure `0`. Otherwise let `μ = harmonicMeasure Ω z`, `HMD.IsHarmonicMeasure Ω z μ`. (`Ω = ∅`: then `closure Ω = ∅`, every `u` is admissible, and `u(z) = ∫u dμ` with `u = 1` and `μ` supported on `∅`: contradiction, covered by the next case.)
*`z ∉ closure Ω`*: `u(w) = min(1, d(w, closure Ω)/d(z, closure Ω))`… simpler: `u = indicator of {z}`: `0` on `closure Ω`, so `HarmonicOnNhd u Ω` (`Ω` open, `u = 0` near each point of `Ω` because `{z}ᶜ` is open) and continuous on `closure Ω`; `μ` is supported on `frontier Ω ∌ z`, so `∫u dμ = 0 ≠ 1 = u(z)`: impossible.
*`z ∈ frontier Ω`*: let `v` solve the Dirichlet problem with data `w ↦ |w-z|` (`hD`). `∫v dμ = v(z) = 0`, and on `frontier Ω` `v(w) = |w-z| ≥ 0`: so `μ`-a.e. `w = z` (`integral_eq_zero_iff_of_nonneg_ae`; `v` is continuous on the compact frontier, so integrable), and `μ(𝕋) = 0` since `z ∉ 𝕋`.

## 3. Harnack (already proved in the file, by rv2, with `HarmonicOnNhd.harnack_inequality_center`)
```lean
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
```
`z = mob a ζ`, `|ζ| = ρ(a,z) ≤ c`. `h(ζ) = g(b, mob a ζ) = g(mob a b, ζ)` is harmonic and `≥ 0` in `𝔻 \ {mob a b}`, `|mob a b| = ρ(a,b) ≥ δ`. For `c < s < δ` Harnack's inequality on `|ζ| ≤ s` gives `h(ζ) ≤ (s+c)/(s-c) h(0)` (`|ζ| ≤ c`); let `s → δ` (`HMD.harmonicOnNhd_green`, `HMD.green_mob_mob`; Tau Ceti `Harnack.Planar`).
(Direct proof: with `p = |mob a b|`, `g(mob a b, ζ) = log|1-p̄ζ|/|ζ-p| ≤ log((1-pc)/(p-c))`, and compare with `log 1/p`; Harnack is simpler.) `δ ≤ ρ(a,b) < 1`; `0 ≤ ρ(a,z) ≤ c`.

## 4. From harmonic measure to sums
```lean
/-- If the harmonic measures of `∂𝔻` in the domains `𝔻 \ ⋃_{a ≠ b} D(a, c)` at the points `b ∈ Λ`
are bounded below, then the sums of Green functions are bounded. -/
theorem exists_sum_green_le_of_harmonicMeasure (hΛ : HMD.IsSeparatedSeq Λ) (hc : c ∈ Ioo (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ b ∈ Λ, ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
      (sphere (0 : ℂ) 1)) :
    ∃ K : ℝ, ∀ b ∈ Λ, ∀ F : Finset ℂ, (∀ a ∈ F, a ∈ Λ ∧ a ≠ b) →
      ∑ a ∈ F, HMD.green a b ≤ K
```
Let `δ < 1` be a separation constant, `ω_S^c(b) = ω(b, 𝕋, champagne S c)`, `S ⊆ Λ\{b}`. Fix `c' ∈ (0, c]`, `c' < δ`, with `q := (1-ε)(δ+c')/(δ-c') < 1` (explicitly: take `δ ≤ 1/2` and `c' = min(c, δε/(2+ε))`; then `(δ+c')/(δ-c') ≤ 1+ε` and `q ≤ 1-ε² < 1`. Treat `Λ = ∅` first, `K = 0`; otherwise `ε ≤ 1`, as harmonic measure is a probability measure or `0`).
*Finite sets*. By section 2 (`champagne (Λ\{b}) c` is open, contained in `𝔻` and Dirichlet: `HMD.isOpen_champagne`, `isDirichletDomain_champagne`; subsets of separated sets are separated), `ε > 0` implies `b ∈ champagne (Λ\{b}) c`. For finite `S ⊆ Λ\{b}`: `ε ≤ ω_S^c(b)` (`HMD.harmonicMeasure_champagne_mono`).
*Smaller bubbles*: `ω_S^c(b) ≤ ω_S^{c'}(b)`: let `u, u'` be the solutions of `HMD.exists_outer_solution` for `c`, `c'`. `champagne S c ⊆ champagne S c'`. On `frontier (champagne S c)`: on `𝕋`, `u = u' = 1` (`closure (champagne S c) ⊆ closure (champagne S c')`), on the bubbles `u = 0 ≤ u'`. `HMD.le_of_le_frontier`.
*Main step*: let `F ⊆ Λ` be finite, nonempty, `M = max_{b∈F}∑_{a∈F\{b}}g(a,b)`, attained at `b`; `S = F\{b}`. On `champagne S c'` compare `U = ∑_{a∈S}g(a,·)` with `m(1-u')`, `m = log(1/c') + ((δ+c')/(δ-c'))M`. Both are harmonic, continuous on the closure (`HMD.harmonicOnNhd_sum_green`, `continuousOn_sum_green`).
On `𝕋`: `U = 0 = m(1-1)`. At a frontier point `z ∈ 𝔻`, `ρ(a,z) = c'` for some `a ∈ S`, `u'(z) = 0` and `U(z) = log(1/c') + ∑_{a'∈S\{a}}g(a',z) ≤ log(1/c') + ((δ+c')/(δ-c'))∑_{a'∈S\{a}}g(a',a) ≤ m` by section 3 (with `b := a'`), since `S\{a} ⊆ F\{a}` and terms are `≥ 0`. So
`M = U(b) ≤ m(1-u'(b)) ≤ m(1-ε) = (1-ε)log(1/c') + qM`, hence `M ≤ (1-ε)log(1/c')/(1-q) =: K`, independent of `F`. (`b ∈ champagne S c'`: `ρ(a,b) ≥ δ > c'`.) For `b ∈ Λ` and `F₀ ⊆ Λ\{b}` finite apply this to `F = F₀ ∪ {b}`. ∎

## 5. The theorem
```lean
/-- **Theorem 3.1** (Garnett, Gehring, Jones). A separated sequence `Λ` is interpolating for `H^∞`
if and only if `inf_{b ∈ Λ} ω(b, ∂𝔻, 𝔻 \ ⋃_{a ≠ b} D(a, c)) > 0` for some `0 < c < 1`. -/
theorem theorem3_1 (hΛ : HMD.IsSeparatedSeq Λ) :
    IsInterpolatingHInf Λ ↔ ∃ c ∈ Ioo (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧ ∀ b ∈ Λ,
      ε ≤ (HMD.harmonicMeasure (HMD.champagne (Λ \ {b}) fun _ ↦ c) b).real
        (sphere (0 : ℂ) 1)
```
(⟸) sections 4 and 1. (⟹) Let `K ≥ 0` be the bound of section 1, `δ` the separation. Choose `c ∈ (0, δ)` with `K/log(1/c) ≤ 1/2`. For `b ∈ Λ`: `b ∈ champagne (Λ\{b}) c`, and `HMD.one_sub_harmonicMeasure_champagne_le`: `1 - ω ≤ ∑'_a g(a,b)/log(1/c) ≤ 1/2`. So `ε = 1/2`. (`∑'` in `[0,∞]` is the supremum of the finite sums.) ∎

## Implementation notes
* In section 4 the constants are normalized first (`δ ≤ 1/2`, `ε ≤ 1`, `c' = min(c, δε/(2+ε))`). The passage to finitely many points and smaller bubbles is `exists_outer_solution_ge`, the comparison in the champagne domain is `sum_green_le_mul_one_sub`.
* In section 5 the harmonic measures are bounded below by `1/2`.

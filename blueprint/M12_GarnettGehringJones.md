# M12 — Theorem 3.1 (`GarnettGehringJones.lean`)

**Paper**: Theorem 3.1, p. 74 (quoted from Garnett, Gehring and Jones). **Depends on**: `HMD` (`Disc`, `HarmonicMeasure`, `Champagne`), `CI` (`Duality`: Carleson's theorem in the half-plane), Tau Ceti `PDE.Harnack.Planar`. **Used by**: M13.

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
*Products and sums*: numbers `ρ ∈ (0,1)`: `∏'_{b≠a}ρ(a,b)` is the infimum of the finite products (Mathlib/CI: look in `CI.Blaschke` for the lemma used there, e.g. `multipliable` of factors in `[0,1]`). (⟹) If `∏' ≥ δ > 0` for all `a`, then each finite product is `≥ δ`, so `∑_F g ≤ log 1/δ =: K`. (⟸) If the finite sums are `≤ K`, the
finite products are `≥ e^{-K}`, and so is `∏'`. (`δ > 0` real with `ofReal δ ≤ carlesonDelta Z`; for `Λ = ∅` the infimum is `∞`; fine.)

## 2. Points outside the domain
```lean
/-- For a point `z` of the disk outside a bounded Dirichlet domain `Ω ⊆ 𝔻`, the harmonic measure of
the circle is `0`, by the conventions of the definition. -/
theorem harmonicMeasure_sphere_eq_zero_of_notMem {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ𝔻 : Ω ⊆ 𝔻)
    (hD : HMD.IsDirichletDomain Ω) {z : ℂ} (hz : z ∈ 𝔻) (hzΩ : z ∉ Ω) :
    (HMD.harmonicMeasure Ω z).real (sphere (0 : ℂ) 1) = 0
```
If no measure represents `z`, the definition gives the measure `0`. Otherwise let `μ = harmonicMeasure Ω z`, `HMD.IsHarmonicMeasure Ω z μ`. (`Ω = ∅`: then `closure Ω = ∅`, every `u` is admissible, and `u(z) = ∫u dμ` with `u = 1` and `μ` supported on `∅`: contradiction, covered by the next case.)
*`z ∉ closure Ω`*: `u(w) = min(1, d(w, closure Ω)/d(z, closure Ω))`… simpler: `u = indicator of {z}`: `0` on `closure Ω`, so `HarmonicOnNhd u Ω` (`Ω` open, `u = 0` near each point of `Ω` because `{z}ᶜ` is open) and continuous on `closure Ω`; `μ` is supported on `frontier Ω ∌ z`, so `∫u dμ = 0 ≠ 1 = u(z)`: impossible.
*`z ∈ frontier Ω`*: let `v` solve the Dirichlet problem with data `w ↦ |w-z|` (`hD`). `∫v dμ = v(z) = 0`, and on `frontier Ω` `v(w) = |w-z| ≥ 0`: so `μ`-a.e. `w = z` (`integral_eq_zero_iff_of_nonneg_ae`; `v` is continuous on the compact frontier, so integrable), and `μ(𝕋) = 0` since `z ∉ 𝕋`.

## 3. Harnack
```lean
/-- Harnack's inequality for the Green function near a point `a`, with a constant that tends to `1`:
if `ρ(a, b) ≥ δ` and `ρ(a, z) = c < δ`, then `g(b, z) ≤ (δ + c)/(δ - c) g(b, a)`. -/
theorem green_le_mul_green {a b z : ℂ} {δ : ℝ} (ha : a ∈ 𝔻) (hb : b ∈ 𝔻) (hz : z ∈ 𝔻)
    (hc : c < δ) (hab : δ ≤ HMD.rho a b) (haz : HMD.rho a z ≤ c) :
    HMD.green b z ≤ (δ + c) / (δ - c) * HMD.green b a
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
Let `δ < 1` be a separation constant, `ω_S^c(b) = ω(b, 𝕋, champagne S c)`, `S ⊆ Λ\{b}`. Fix `c' ∈ (0, c]`, `c' < δ`, with `q := (1-ε)(δ+c')/(δ-c') < 1` (possible: `(δ+c')/(δ-c') → 1`; note `ε ≤ 1` if `Λ ≠ ∅`).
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

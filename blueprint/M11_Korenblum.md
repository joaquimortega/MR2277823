# M11 — The first half of Theorem 2.5 (`Korenblum.lean`)

**Paper**: Theorem 2.5, pp. 71–72 (quoted from Korenblum and Seip, with a sketch of a proof by Bruna and Massaneda). **Depends on**: M09 (only `exists_enorm_sq_le_setLIntegral`), M10, `HMD.Disc`. **Used by**: no other module. The other half (`Λ` a uniqueness set ⟹ `D_K(Λ) ≥ τ`, i.e. the construction of functions with prescribed zeros) is **not** formalized.

The sketch in the paper gives the result up to constants, and one step is wrong: `g(0, y, F(E)) ≥ c(1-|y|)` fails for `y` near the boundary of `F(E)` and near its corners (NOTEBOOK). The proof below is new as far as we know; it is short and gives the sharp constant. Idea: apply the maximum principle to
`log|f| + ∑_a log 1/|φ_a|` in the domain `Ω = {1 - |z| > c(d(z,E)+η)^{1+ε}}`, which contains the flower and is tangent to the circle at `E`, so that the Green function of `Ω` is comparable to that of `𝔻` on the flower with constant `1 + O(c)`; all harmonic majorants are explicit Poisson integrals. No harmonic measure, no
Green function of `Ω`, no regularity of `∂Ω` is needed.

## 1. Poisson integrals
```lean
/-- The Poisson integral of a function on the unit circle. -/
def poissonInt (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * u ζ) 0 1

theorem poissonInt_zero (u : ℂ → ℝ) : poissonInt u 0 = Real.circleAverage u 0 1

/-- A Poisson integral is the real part of a holomorphic function. -/
theorem exists_re_eq_poissonInt (hu : CircleIntegrable u 0 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G 𝔻 ∧ ∀ z ∈ 𝔻, (G z).re = poissonInt u z := by
  have hu' : CircleIntegrable (fun ζ ↦ (u ζ : ℂ)) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu ⊢
    exact Complex.ofRealCLM.integrable_comp hu
  have hs : ∀ z ∈ ball (0 : ℂ) 1, z ∉ sphere (0 : ℂ) |1| := fun z hz h ↦ by
    rw [abs_one, mem_sphere_zero_iff_norm] at h
    exact (mem_ball_zero_iff.1 hz).ne h
  refine ⟨_, (differentiableOn_circleAverage_herglotzRieszKernel_smul hu').mono hs, fun z hz ↦ ?_⟩
  rw [re_circleAverage_herglotzRieszKernel_smul hu (hs z hz), poissonInt,
    ← poissonKernel_eq_re_herglotzRieszKernel]
  rfl

/-- If `u ≥ 0` and `u ≥ m` at almost all points of the circle at distance at most `2 (1 - |z|)`
from `z`, then the Poisson integral of `u` at `z` is at least `m / (4π)`. -/
theorem le_poissonInt (hu : CircleIntegrable u 0 1) (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ u ζ)
    (hz : z ∈ 𝔻) {m : ℝ}
    (h : ∀ᵐ θ : ℝ, ‖circleMap 0 1 θ - z‖ ≤ 2 * (1 - ‖z‖) → m ≤ u (circleMap 0 1 θ)) :
    m / (4 * Real.pi) ≤ poissonInt u z

/-- `log 1/d(z, E)` is at most the Poisson integral of its boundary values. -/
theorem poissonInt_log_infDist_le (hE : (E : Set ℂ) ⊆ sphere 0 1) (hne : E.Nonempty) (hz : z ∈ 𝔻) :
    poissonInt (fun ζ ↦ Real.log (infDist ζ E)) z ≤ Real.log (infDist z E)
```
* `poissonKernel 0 z ζ = (|ζ|² - |z|²)/|ζ - z|²`; at `z = 0`, `|ζ| = 1`, it is `1`.
* `exists_re_eq_poissonInt` (already proved in the file, by rv2): `G(z) = circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ * u ζ) 0 1 = (1/2π)∫ (e^{iθ}+z)/(e^{iθ}-z) u(e^{iθ}) dθ`; `poissonKernel_eq_re_herglotzRieszKernel`; `Re` commutes with the integral. Holomorphic: differentiation under the integral sign
  (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`; the `z`-derivative `2e^{iθ}/(e^{iθ}-z)²` is bounded by `2/(1-r)²` on `|z| < r`), or Tau Ceti `Complex.Herglotz.Basic` (`differentiableOn_herglotzTransform`).
* `le_poissonInt`: `δ = 1-|z| ∈ (0,1]`, `z* = z/|z|` (or `1` if `z = 0`), `z* = e^{iα}`. If `|θ - α| ≤ δ`, `|e^{iθ} - z| ≤ |e^{iθ}-e^{iα}| + δ ≤ 2δ`, and `P_z = (1-|z|²)/|e^{iθ}-z|² ≥ δ/(4δ²)`. The arc has length `2δ ≤ 2 < 2π`. So `P[u](z) ≥ (1/2π)·2δ·(1/4δ)·m = m/4π`.
  (Write it as `P_z u ≥ u/(4δ) ≥ m/(4δ)` on the arc, so `m` may have any sign; `P_z u ≥ 0` elsewhere. Integrate over `(α - π, α + π)`; `P_z u` is integrable, `P_z` being continuous and bounded.)
* `poissonInt_log_infDist_le`: let `e ∈ E` with `infDist z E = |z - e|` (`E` finite, `IsCompact.exists_infDist_eq_dist`). `log d(ζ,E) ≤ log|ζ - e|` for `ζ ∉ E` (a.e.), `P_z ≥ 0`, so `P[log d](z) ≤ P[log|·-e|](z) = log|z - e|` by `circleAverage_poissonKernel_smul_log₀`.

## 2. The growth of `f` in mean
```lean
/-- The growth of `f ∈ B_τ`, in mean: `log |f(z)| ≤ τ log 1/(1-|z|) + P[u](z)` with `u ≥ 0`
integrable on the circle. -/
theorem exists_log_norm_le (hf : MemBergman τ f) :
    ∃ u : ℂ → ℝ, CircleIntegrable u 0 1 ∧ (∀ ζ, 0 ≤ u ζ) ∧
      ∀ z ∈ 𝔻, f z ≠ 0 → Real.log ‖f z‖ ≤ τ * Real.log (1 / (1 - ‖z‖)) + poissonInt u z
```
Let `N = ‖f‖²`, `δ = 1-|z|`, `B = D(z, δ/2)`. By `exists_enorm_sq_le_setLIntegral`, `|f(z)|² ≤ C₀ δ^{-2-(2τ-1)}∫_B|f|²dm`, that is `|f(z)|²δ^{2τ} ≤ C₀δ^{-1}∫_B|f|²dm`. For `ζ ∈ 𝕋` define
`A(ζ) = ∫_{w∈𝔻, |w-ζ| ≤ 5(1-|w|)} |f(w)|²(1-|w|)^{-1} dm(w) ∈ [0,∞]`.
(i) *`A` is integrable*: by Tonelli `∫_𝕋 A|dζ| = ∫|f|²(1-|w|)^{-1}·|{ζ : |ζ-w| ≤ 5(1-|w|)}| dm(w) ≤ C N`: let `s = 1-|w|`; on the set `1 ≤ 25s²/|ζ-w|²`, and since the Poisson kernel has mean `1` (`InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul` with `f = 1`), `∫_0^{2π}dθ/|e^{iθ}-w|² = 2π/(1-|w|²) ≤ 2π/s`; so its measure is `≤ 50πs`. So `A < ∞` a.e. on `(0,2π]`, and a.e. on `ℝ` because the exceptional set is `2π`-periodic (countable union of translates).
(ii) *If `ζ ∈ 𝕋`, `|ζ-z| ≤ 2δ` and `w ∈ B`*, then `1-|w| ≥ δ/2`, `|w-ζ| ≤ 5δ/2 ≤ 5(1-|w|)`, `(1-|w|)^{-1} ≥ 2/(3δ)`: so `δ^{-1}∫_B|f|²dm ≤ (3/2)A(ζ)`, and `|f(z)|²δ^{2τ} ≤ C₁A(ζ)`.
Put `u(ζ) = 2π log(1 + C₁(A ζ).toReal)` (value `0` where `A = ∞`). `0 ≤ u ≤ 2πC₁A`: integrable. For a.e. `ζ` with `|ζ-z| ≤ 2δ`: `2 log|f(z)| + 2τ log δ ≤ log(1+C₁A(ζ)) = u(ζ)/2π`. Let `m = 4π max(0, log|f(z)| + τ log δ)`: `m ≤ u(ζ)`; by `le_poissonInt` `m/4π ≤ P[u](z)`. ∎
(`u` must be measurable: `A` is, by `Measurable.lintegral_prod_right'`; use `(1-|w|)^{2τ-2}` as the total weight, and replace `f` by `𝔻.indicator f`, since `f` is arbitrary outside `𝔻`.)

## 3. The Green potentials
```lean
/-- The domain `{z ∈ 𝔻 : 1 - |z| > c (d(z, E) + η)^{1+ε}}`, which contains the flower of `E` up to
its points close to `E`. -/
def petal (E : Finset ℂ) (c η ε : ℝ) : Set ℂ :=
  {z | c * (infDist z E + η) ^ (1 + ε) < 1 - ‖z‖}

/-- The Green potentials of the points of the flower on the boundary of the larger domain: for `c`
small, `∑ log 1/ρ(z, a)` is at most the Poisson integral of a function of mean at most
`C c ∑ (1 - |a|)`. The constants depend only on `ε`. -/
theorem exists_sum_green_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ c ∈ Ioc 0 c₀, ∀ E : Finset ℂ, E.Nonempty →
      (E : Set ℂ) ⊆ sphere 0 1 → ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ flower E) →
      ∀ η : ℝ, 0 < η → (∀ a ∈ S, η ≤ 1 - ‖a‖) →
      (∀ a ∈ S, a ∈ petal E c η ε) ∧
      ∃ v : ℂ → ℝ, CircleIntegrable v 0 1 ∧
        Real.circleAverage v 0 1 ≤ C * c * ∑ a ∈ S, (1 - ‖a‖) ∧
        ∀ z ∈ frontier (petal E c η ε), ∑ a ∈ S, HMD.green a z ≤ poissonInt v z
```
Put `d = d(·,E)`, `t = 1-|a|` for `a ∈ S`. *For `a` in the flower*, `d(a,E) ≤ d(a/|a|,E) + t ≤ 2t`; `η ≤ t`, so `c(d(a)+η)^{1+ε} ≤ c(3t)^{1+ε} ≤ 9ct < t` if `c < 1/9` (`t, ε ≤ 1`; for `3t ≤ 1` use `(3t)^{1+ε} ≤ 3t`; in general `(3t)^{1+ε} ≤ 3^{1+ε}t^{1+ε} ≤ 9t`): `a ∈ petal`.
*Frontier*: `petal` is open (continuity) and is contained in `|z| ≤ 1 - cη^{1+ε}`; at a frontier point `z`, `δ := 1-|z| = c(d(z)+η)^{1+ε}`, `0 < δ`, `z ∈ 𝔻`. As `d(z)+η ≤ 3`, `δ ≤ 9c(d(z)+η)`.
*(a) `ρ(z,a) ≥ 1/2`.* Suppose `ρ < 1/2`. Then `δ ≥ t(1-ρ)/(1+ρ) ≥ t/3` (`HMD.one_sub_norm_mul_le`). And `|z-a| = ρ|1-āz| ≤ ½(|1-āz|)`, `|1-āz| ≤ (1-|a|²) + |a||a-z| ≤ 2t + |z-a|`, so `|z-a| ≤ 2t`, `d(z) ≤ 4t`, `δ ≤ 9c·5t = 45ct < t/3` if `c < 1/135`. Contradiction.
*(b)* `green a z = ½log(1/ρ²) ≤ (1-ρ²)/(2ρ²) ≤ 2(1-ρ²) = 2(1-|z|²)(1-|a|²)/|1-āz|² ≤ 8δt/|1-āz|²` (`HMD.green_le_of_le_rho` gives a similar bound directly; `HMD.one_sub_rho_sq`).
*(c) Majorant.* `v_a(ζ) = C₂ c (d(ζ)+η)^{1+ε} t/|1-āζ|²` on `𝕋`. Let `|ζ-z| ≤ 2δ`, `ζ ∈ 𝕋`. `|d(ζ)-d(z)| ≤ 2δ ≤ 18c(d(z)+η) ≤ ½(d(z)+η)` if `c ≤ 1/36`, so `(d(ζ)+η)^{1+ε} ≥ ¼(d(z)+η)^{1+ε}`, i.e. `c(d(ζ)+η)^{1+ε} ≥ δ/4`. `|1-āζ| ≤ |1-āz| + 2δ ≤ 3|1-āz|` (`δ ≤ 1-|z||a| ≤ |1-āz|`). So
`v_a(ζ) ≥ (C₂/36)δt/|1-āz|²`. By `le_poissonInt`, `P[v_a](z) ≥ (C₂/144π)δt/|1-āz|² ≥ green a z` for `C₂ = 1152π`.
*(d) Mean.* `|1-āζ| = |ζ-a|` on `𝕋`, and `t ≤ |ζ-a|`; `d(ζ) ≤ |ζ-a| + d(a) ≤ 3|ζ-a|`, `η ≤ t ≤ |ζ-a|`: `d(ζ)+η ≤ 4|ζ-a|`. So `v_a(ζ) ≤ 16C₂ct|ζ-a|^{ε-1}`. If `a* = a/|a|`, `|ζ-a*| ≤ |ζ-a|+t ≤ 2|ζ-a|`, so `|ζ-a|^{ε-1} ≤ 2|ζ-a*|^{ε-1}` (`0 < ε ≤ 1`), and
`(1/2π)∫_𝕋|ζ-a*|^{ε-1} = (1/2π)∫_{-π}^{π}|e^{iθ}-1|^{ε-1}dθ ≤ (1/π)∫_0^π (2θ/π)^{ε-1}dθ = 1/ε·(…) =: I_ε < ∞`. (At `ζ = a*`, `0^{ε-1}` is `0` in Lean for `ε < 1`: a null set; if `a = 0` take `a* = 1`: `|ζ-a*| ≤ 2 = 2|ζ-a|`, the same estimate.) So the mean of `v_a` is at most `C c t`, `C = 32C₂I_ε`. Take `v = ∑_{a∈S}v_a`
(continuous on `𝕋`, since `|1-āζ| ≥ t > 0`, so circle integrable), and `P` is additive (finite sums of integrable functions). `c₀ = 1/200`. If `S = ∅` take `v = 0`; otherwise `η ≤ 1-|a| ≤ 1`. ∎

## 4. The estimate
```lean
/-- The estimate behind Theorem 2.5: for `f ∈ B_τ` with `f(0) ≠ 0` and `τ' > τ`, the Blaschke sums
of finite sets of zeros in the flower of `E` are at most `τ' κ̂(E) + C`. -/
theorem exists_sum_log_le_entropy (hτ : 0 < τ) (hf : MemBergman τ f) (h0 : f 0 ≠ 0) {τ' : ℝ}
    (hτ' : τ < τ') :
    ∃ C : ℝ, ∀ E : Finset ℂ, E.Nonempty → (E : Set ℂ) ⊆ sphere 0 1 →
      ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ flower E ∧ f a = 0) →
        ∑ a ∈ S, Real.log (1 / ‖a‖) ≤ τ' * entropy E + C
```
Fix `ε ∈ (0,1]` with `τ(1+ε)/(1-ε) ≤ τ'`, `ε < 1`, and then `c ∈ (0, c₀]` with `Cc ≤ ε`. These are fixed; `E`, `S` are arbitrary. `a ∈ S` ⟹ `a ≠ 0`. Choose `η ∈ (0,1]` with `η ≤ 1-|a|` for all `a ∈ S`. `Ω = petal E c η ε`, open, bounded, closure in `𝔻`; `0 ∈ Ω`: `c(1+η)^{1+ε} ≤ 4c < 1` (`d(0,E) = 1`).
Let `F = f/∏_{a∈S}φ_a`, `φ_a(z) = (z-a)/(1-āz)`, holomorphic in `𝔻` (removable singularities; divide by one factor at a time with `dslope`: `f = (z-a)f₁`; so `F = f_S·∏(1-āz)` with `f = f_S∏(z-a)`), `|F(0)| = |f(0)|∏1/|a|`.
*On `∂Ω`*: if `F(z) ≠ 0` then `f(z) ≠ 0` (note `S ⊂ Ω`, so `z ∉ S`), `log|F(z)| = log|f(z)| + ∑_S green a z`. By section 2, with `1-|z| = c(d(z)+η)^{1+ε}`:
`log|f(z)| ≤ τlog(1/c) + τ(1+ε)log(1/(d(z)+η)) + P[u](z) ≤ τlog(1/c) - τ(1+ε)log d(z) + P[u](z)`, and `-log d(z) ≤ -P[log d](z)` (section 1). With section 3: `log|F| ≤ τlog(1/c) + P[h]`, `h = u + v - τ(1+ε)log d`, circle integrable.
*Maximum principle*: `P[h] = Re G` on `𝔻`, `G` holomorphic. `H = Fe^{-G}` is holomorphic on a neighbourhood of `Ω̄`, `|H| ≤ c^{-τ}` on `∂Ω`; so `|H(0)| ≤ c^{-τ}` (`Complex.norm_le_of_forall_mem_frontier_norm_le`): `log|f(0)| + ∑_S log(1/|a|) ≤ τlog(1/c) + avg h`.
*Conclusion*: `avg h ≤ avg u + Cc∑_S(1-|a|) + τ(1+ε)(κ̂(E) + C_E)` (`exists_neg_circleAverage_log_infDist_le`), and `1-|a| ≤ log(1/|a|)`. So `(1-ε)∑_S log(1/|a|) ≤ τ(1+ε)κ̂(E) + C_f`, `C_f` independent of `E` and `S`. Divide by `1-ε`; `κ̂(E) ≥ 0` (`entropy_nonneg`) gives `≤ τ'κ̂(E) + C`. ∎

## 5. The theorem
```lean
/-- If `f ∈ B_τ` vanishes on `Λ` and is not identically zero, then `D_K(Λ) ≤ τ`. -/
theorem korenblumDensity_le_of_memBergman (hτ : 0 < τ) (hf : MemBergman τ f)
    (hf0 : ¬ EqOn f 0 𝔻) (hΛ : ∀ a ∈ Λ, f a = 0) : korenblumDensity Λ ≤ ENNReal.ofReal τ

/-- **Theorem 2.5**, first half (Korenblum, Seip): if `D_K(Λ) > τ`, then `Λ` is a uniqueness set for
`B_τ`. -/
theorem theorem2_5_uniqueness (hτ : 0 < τ) (h : ENNReal.ofReal τ < korenblumDensity Λ) :
    IsUniquenessBergman τ Λ
```
* *Reduction to `f(0) ≠ 0`*: `f` is not `0`, so `f(z) = z^m g(z)` on `𝔻`, `g` holomorphic, `g(0) ≠ 0` (`AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff`, and `g = f/z^m` outside `0`). `g ∈ B_τ`: `|g| ≤ 2^m|f|` for `|z| ≥ 1/2`, `g` bounded for `|z| ≤ 1/2`, where the weight is bounded. `g = 0` on `Λ∩𝔻\{0}`.
* Let `A > τ`. By section 4 with `τ' = A`, for every finite `S ⊆ (Λ∩F(E))\{0}`, `∑_S log(1/|a|) ≤ Aκ̂(E) + C`; the term of `a = 0` is `ofReal(log(1/0)) = 0`. So `σ(Λ,E) ≤ ofReal(max(Aκ̂(E)+C, 0))` (`ENNReal.tsum_le_of_sum_le`-type), finite, and `σ - Aκ̂ ≤ max(C,0)` as `κ̂ ≥ 0`. Hence `D_K(Λ) ≤ A`. `A ↓ τ`.
* `theorem2_5_uniqueness` is the contrapositive.

## Implementation notes
* The function `A` of section 2 is `coneInt`; its integral is estimated in `setLIntegral_coneInt_le` and the bound (ii) is `exists_sq_norm_mul_le_coneInt`.
* In section 3 the bound `(d+η)^{1+ε} ≤ 3(d+η)` (`rpow_one_add_le`) replaces the one with the factor `9`; steps (a) and (b) are `half_le_rho` and `green_le_div`, and `v_a` is `majorant`.
* In section 4 the zeros are divided out with `AnalyticOnNhd.exists_eq_prod_pow_smul` (Tau Ceti). The maximum principle is a separate lemma for a holomorphic function with a harmonic majorant on a frontier, `log_norm_apply_zero_le`; the growth on the frontier of `petal` is `mul_log_one_div_le_of_mem_frontier_petal`.
* `ε = min(1/2, (τ'-τ)/(τ'+τ))`.

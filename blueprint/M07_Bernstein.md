# M07 — Functions of exponential type bounded on the real line (`Bernstein.lean`)

**Depends on**: M01, M03, `Holomorphic`; Mathlib `Analysis.Complex.JensenFormula`, Tau Ceti `Complex.JensenFormula`, `HolomorphicFunctions.Montel.Basic`. **Used by**: M08.

## 1. Zeros and type
```lean
/-- A function of exponential type `π t`, bounded on `ℝ`, that vanishes on an injective sequence at
bounded distance from the lattice `ℤ / D`, `D > t`, is zero. -/
theorem eq_zero_of_forall_perturbed_lattice {L M : ℝ} (ht : 0 ≤ t) (htD : t < D)
    (hf : Differentiable ℂ f) (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    {γ : ℤ → ℝ} (hinj : Function.Injective γ) (hγ : ∀ k, |γ k - k / D| ≤ L)
    (h0 : ∀ k, f (γ k) = 0) : f = 0
```
Suppose `f ≠ 0`. *Centre*: there is `x₀ ∈ ℝ` with `f(x₀) ≠ 0` (otherwise `f = 0` by the identity theorem). Replace `f` by `f(· + x₀)` and `γ` by `γ - x₀`, `L` by `L' = L + |x₀|`; the bound on `f` does not change (`Im(z + x₀) = Im z`). So assume `f(0) ≠ 0`, and note
`γ_k ≠ 0` for all `k`. `M > 0`.
*Jensen* on `|z| = R`: `∑_{ζ : f(ζ)=0, |ζ|≤R} m(ζ) log(R/|ζ|) + log|f(0)| = circleAverage log|f| 0 R` (`AnalyticOnNhd.circleAverage_log_norm`). All terms are nonnegative, the divisor is `≥ 1` at each zero. So for a finite set `T` of zeros in `0 < |ζ| ≤ R`:
`∑_{ζ∈T} log(R/|ζ|) + log|f(0)| ≤ log M + πt R · (1/2π)∫_0^{2π}|sin θ| dθ = log M + 2tR`.
(`circleAverage` of `z ↦ |Im z|` on `|z| = R` is `2R/π`. `log|f| ≤ log M + πt|Im z|` pointwise where `f ≠ 0`; where `f(z) = 0`, `Real.log 0 = 0`: choose `M ≥ 1`.)
*Lower bound of the sum*. Let `K ∈ ℕ`, `K ≥ 1`, `R = K/D + L'`, and `T = {γ_k : |k| ≤ K}`: `2K + 1` different zeros, `0 < |γ_k| ≤ |k|/D + L' ≤ R`. `∑ log(R/|γ_k|) ≥ 2∑_{k=1}^{K} log(R/(k/D + L'))` (drop `k = 0`, nonnegative). As `k ↦ log(k/D + L')` is
increasing, `∑_{k=1}^{K} log(R/(k/D+L')) ≥ ∫_1^{K} … `; more simply: `R/(k/D+L') = (K + DL')/(k + DL') `, and with `q = ⌈DL'⌉`, `(K + DL')/(k + DL') ≥ (K + q)/(k + q)` (as `K ≥ k`, the quotient decreases when the same number is added). So
`∑_{k=1}^K ≥ K log(K+q) - log((K+q)!/q!) ≥ K log(K + q) - log((K+q)!) ≥ K log(K+q) - (K+q) log(K+q) + (K + q) - log(K+q) - 1 ≥ K - (q+1) log(K+q) - 1` by `n! ≤ e·n·(n/e)^n`-type Stirling bound (`log n! ≤ n log n - n + log n + 1`; section 4). Hence `2K - O(log K) ≤ 2tR + C = 2tK/D + O(1)`. Divide by `K → ∞`: `1 ≤ t/D`, contradiction with `t < D`. ∎

## 2. Beurling's inequality
```lean
/-- Beurling's inequality: if `t < D⁻_BN(Λ)`, then `sup_ℝ |f| ≤ K sup_Λ |f|` for the functions of
exponential type `π t` bounded on `ℝ`. -/
theorem exists_norm_le_mul_of_lt_bnLowerDensity (ht : 0 ≤ t) (hΛ : IsSeparatedReal Λ)
    (h : ENNReal.ofReal t < bnLowerDensity Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|)) →
      ∀ m : ℝ, (∀ a ∈ Λ, ‖f a‖ ≤ m) → ∀ x : ℝ, ‖f x‖ ≤ K * m
```
Choose `D` with `t < D`, `ofReal D < D⁻_BN(Λ)`, and `L` from `exists_enumeration_of_lt_bnLowerDensity`. Suppose there is no `K`. Then for every `n ≥ 1` there is `f_n` (type `πt`, bounded on `ℝ`), `m_n` with `|f_n| ≤ m_n` on `Λ` and `x` with `|f_n(x)| > n m_n`. `m_n ≥ 0`
since `Λ ≠ ∅` (its density is positive). Let `s_n = sup_ℝ |f_n| ∈ (0, ∞)` (finite by the type bound at real points), and `x_n` with `|f_n(x_n)| ≥ s_n/2`. Put `h_n(z) = f_n(z + x_n)/s_n`. Then: `|h_n(x)| ≤ 1` on `ℝ`, so `|h_n(z)| ≤ e^{πt|Im z|}` by
`norm_le_of_forall_real_le`; `|h_n(0)| ≥ 1/2`; and `|h_n(a - x_n)| ≤ m_n/s_n < 1/n` for `a ∈ Λ`. Let `γ^n` be the enumeration in `Λ - x_n`: `|h_n(γ^n_k)| ≤ 1/n`.
*Compactness*: (i) `(h_n)` is locally bounded, so by Montel a subsequence converges locally uniformly on `ℂ` to an entire `h`, `|h(z)| ≤ e^{πt|Im z|}`, `|h(0)| ≥ 1/2`. (ii) `γ^n ∈ ∏_k [k/D - L, k/D + L]`, a compact metrizable space
(`isCompact_univ_pi`, countable product: `IsCompact.isSeqCompact`/`tendsto_subseq`), so along a further subsequence `γ^n_k → γ_k` for every `k`, `|γ_k - k/D| ≤ L`. As the `γ^n_k` (`k ∈ ℤ`) are different points of a translate of `Λ`, `|γ^n_k - γ^n_j| ≥ δ_Λ`, so
`|γ_k - γ_j| ≥ δ_Λ`: `γ` is injective. By locally uniform convergence and continuity `h(γ_k) = lim h_n(γ^n_k) = 0`. Section 1 gives `h = 0`, contradiction with `|h(0)| ≥ 1/2`. ∎
*Lean*: if `m` may be negative in the statement: then `Λ`'s hypothesis `‖f a‖ ≤ m` fails because `Λ ≠ ∅`. An alternative to subsequences is an ultrafilter on `ℕ` for (ii).

## 3. A weak form of Theorem 2.1
```lean
/-- A weak form of the first half of Theorem 2.1, from Jensen's formula: if
`liminf n_Λ(r)/(2r) > τ`, then `Λ` is a uniqueness set for `PW_τ`. -/
theorem isUniquenessPW_of_lt_liminf (hτ : 0 ≤ τ)
    (h : ENNReal.ofReal τ <
      liminf (fun r : ℝ ↦ ((Λ ∩ Icc (-r) r).encard : ℝ≥0∞) / ENNReal.ofReal (2 * r)) atTop) :
    IsUniquenessPW τ Λ
```
Let `f ∈ PW_τ`, `f = 0` on `Λ`, `f ≠ 0`. `f` is bounded on `ℝ` by its type bound at real points, `|f(z)| ≤ M e^{πτ|Im z|}`. Choose `D > τ` (`D > 0`) and `r₀` with `#(Λ ∩ [-r, r]) ≥ 2Dr` for `r ≥ r₀`. If some `Λ ∩ [-r, r]` is infinite, `Λ` has an accumulation point and `f = 0`
(`isUniquenessPW_of_accPt`). Otherwise use Jensen as in section 1, with the zero at `0`, if any, removed: let `f(z) = z^m g(z)`, `g(0) ≠ 0` (or divide by `z^m` with `AnalyticAt` order; or translate to a real `x₀` with `f(x₀) ≠ 0`: `#(Λ ∩ [x₀ - r, x₀ + r]) ≥ 2D(r - |x₀|)`, which is simpler). With
`n(s)` the number of zeros in `0 < |ζ - x₀| ≤ s`, `∑ log(R/|ζ - x₀|) = ∫_0^R n(s)/s ds ≥ ∫_{r₁}^R (2D(s - |x₀|))/s ds = 2DR - O(log R)`, and it is `≤ 2τR + O(1)`. So `D ≤ τ`, contradiction. ∎
(Both sections are proved through the common lemma below, without integrals.)

## 4. The common lemma of sections 1 and 3 (prove it first)
```lean
private theorem le_of_forall_exists_zeros {t D C M : ℝ} (ht : 0 ≤ t) (hD : 0 < D) (hC : 0 ≤ C)
    (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hM : ∀ z : ℂ, ‖f z‖ ≤ M * Real.exp (Real.pi * t * |z.im|))
    (hz : ∀ J : ℕ, ∃ ζ : ℕ → ℂ, InjOn ζ (Iio J) ∧
      ∀ j < J, f (ζ j) = 0 ∧ ‖ζ j‖ ≤ (j + 1) / (2 * D) + C) : D ≤ t
```
*Proof*. `R = J/(2D) + C`, `q = ⌈2DC⌉₊`. Jensen: `∑_{j=1}^{J} log((J+2DC)/(j+2DC)) + log|f(0)| ≤ log(max M 1) + 2tR`. Each term is `≥ log((J+q)/(j+q)) ≥ 0`, and by F6 the sum is `≥ J - (q+1)log(J+q) - 1` (also checked numerically for
`q < 30`, `J ≤ 500`). Since `2tR = tJ/D + 2tC`, division by `J → ∞` gives `1 ≤ t/D`.
§1: after translation the zeros `γ_0, γ_1, γ_{-1}, γ_2, …` satisfy the hypothesis with `C = L + |x₀|`. §3: `C = |x₀| + r₀`, because `#(Λ ∩ [x₀-r, x₀+r]) ≥ 2D(r-|x₀|)` for `r ≥ |x₀| + r₀`; take `r = |x₀| + r₀ + j/(2D)`.
The bound of the factorial (compiled by rv1):
```lean
private theorem log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial) ≤ n * Real.log n - n + Real.log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := Real.one_sub_inv_le_log_of_pos (x := (n + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    rw [Nat.factorial_succ]; push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : (n + 1 : ℝ) * (1 - ((n + 1) / n : ℝ)⁻¹) = 1 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ n + 1)
    rw [h2] at h3
    nlinarith
```

## Implementation notes
* `le_of_forall_exists_zeros` assumes `0 ≤ t`, which the first version of the text did not (it said that no sign was needed): for `t < 0` the pointwise bound of `log|f|` fails at the zeros of `f`. Both uses have `0 ≤ t`.
* Jensen's formula is used through the inequality `sum_log_add_le_circleAverage` of `Holomorphic.lean`, for a finite set of zeros; M09 uses the same lemma.
* In section 2 the normalization of the functions `f_n` (translation, and division by a value close to the supremum) is `exists_normalized`.

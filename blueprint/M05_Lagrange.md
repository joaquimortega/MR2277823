# M05 — Lagrange functions of perturbed lattices (`Lagrange.lean`)

**Depends on**: Mathlib; one bound of `sin` from Tau Ceti. **Used by**: M06. This is the construction behind the sufficiency in Theorem 2.3.

```lean
/-- The Lagrange function of a finite part of a perturbed lattice. The constant depends only on `D`,
`L`, `δ` and `ε`. -/
theorem exists_lagrange {D L δ ε : ℝ} (hD : 0 < D) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : ℤ → ℝ, γ 0 = 0 → (∀ k, |γ k - k / D| ≤ L) → (∀ k, k ≠ 0 → δ ≤ |γ k|) →
      ∀ N : ℕ, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 0 = 1 ∧
        (∀ k : ℤ, k ≠ 0 → |k| ≤ N → g (γ k) = 0) ∧
        ∀ z : ℂ, ‖g z‖ ≤ C * Real.exp (Real.pi * (D + ε) * |z.im|) / (1 + ‖z‖) ^ 2
```

**Scaling.** It is enough to treat `D = 1` (apply it to `γ' = Dγ`, `L' = DL`, `δ' = Dδ`, `ε' = ε/D`, and take `g(z) = g'(Dz)`; `(1 + ‖z‖)² ≤ max(1, 1/D)² (1 + D‖z‖)²`). `L ≥ |γ_0 - 0| ≥ 0` or the statement is vacuous. Put `e_k = γ_k - k`, `|e_k| ≤ L`.
There is `c₁ > 0`, depending on `L, δ`, with `|γ_k| ≥ c₁|k|` for `k ≠ 0` (if `|k| ≥ 2L`, `|γ_k| ≥ |k|/2`; otherwise `|γ_k| ≥ δ ≥ δ|k|/(2L+1)`).

**Definition.** Let `sinc(z) = sin(πz)/(πz)`, entire, `sinc(0) = 1`, zero at the nonzero integers. For `0 < |k| ≤ N` the quotient `sinc(z)/(1 - z/k)` is entire. Define the entire function
`G(z) = sinc(z) ∏_{0<|k|≤N} (1 - z/γ_k)/(1 - z/k)`, i.e. `G = P · R` with `P(z) = ∏(1 - z/γ_k)` and `R` the entire function with `R(z) ∏_{0<|k|≤N}(1 - z/k) = sinc(z)`. (`R` by `N` divisions with `dslope`: an entire
function that vanishes at `k` is `(z - k)` times an entire function; induction over the finite set.) `G(0) = 1`, `G(γ_k) = 0` for `0 < |k| ≤ N`.

**Estimate away from the integers.** Let `z` satisfy `|z - k| ≥ 1/2` for all `k ∈ ℤ`, `k ≠ 0`. Exactly:
`(1 - z/γ_k)/(1 - z/k) = 1 + z e_k/(γ_k (k - z))`.
[`(γ_k - z)k - γ_k(k - z) = z(γ_k - k)`.] So `|G(z)| ≤ |sinc z| exp(∑_{0<|k|≤N} L|z|/(c₁|k||k - z|))`. Claim: `Σ(z) := ∑_{k≠0} |z|/(|k||k-z|) ≤ C₂ + C₂ log(1 + |z|)`. For `|k| ≤ 2|z| + 1`:
`|z|/(|k||k-z|) ≤ 1/|k| + 1/|k-z|` (since `|z| ≤ |k| + |k - z|`); `∑_{0<|k|≤K} 1/|k| ≤ 2(1 + log K)`; and `|k - z| ≥ 1/2`, `|k - z| ≥ |k - Re z|`, so the sum of `1/|k-z|` over the `k` with
`|k| ≤ K`, `K = 2|z|+1`, is at most `C + 2·(1 + log(4K))` (order the integers by their distance to `Re z`: at most two at distance in `[m, m+1)` for each `m ≥ 0`). For `|k| > 2|z| + 1`: `|k - z| ≥ |k|/2`, term `≤ 2|z|/k²`, sum `≤ C`
because `∑_{|k|>K} 1/k² ≤ 4/K`. So `|G(z)| ≤ C₃ |sinc z| (1 + |z|)^{M₀}` with `C₃, M₀` depending on `L, δ` only.
A cruder way with the same result: use dyadic or `log`-free bounds as long as the exponent `M₀` does not depend on `γ, N, z`.
`|sinc z| ≤ e^{π|Im z|}`: `sinc z = ½∫_{-1}^{1} e^{iπsz} ds`; or for `|z| ≥ 1/2` from `|sin πz| ≤ e^{π|y|}`, giving a constant.

**All `z`.** If `|z - k₀| < 1/2` for some integer `k₀ ≠ 0`, the maximum principle on the closed disc `|w - k₀| ≤ 1/2` applies: its boundary points are at distance `≥ 1/2` from every integer. There `|w| ≤ |z| + 1`, `|Im w| ≤ |Im z| + 1/2`
(`Complex.norm_le_of_forall_mem_frontier_norm_le`). So for all `z`: `|G(z)| ≤ C₄ (1 + |z|)^{M₀} e^{π|Im z|}`.

**Decay.** Let `n = ⌈M₀⌉ + 2` and `g(z) = G(z) sinc(εz/n)^n`. `|sinc w| ≤ C₅ e^{π|Im w|}/(1 + |w|)` for all `w` (for `|w| ≤ 1` by `|sinc w| ≤ e^{π|Im w|}`, for `|w| ≥ 1` by `|sin πw| ≤ e^{π|Im w|}`). So
`|g(z)| ≤ C (1 + |z|)^{M₀} e^{π|Im z|} e^{πε|Im z|} (1 + ε|z|/n)^{-n} ≤ C' e^{π(1+ε)|Im z|}(1 + |z|)^{-2}`. `g(0) = 1`, `g(γ_k) = 0`. ∎

*Lean hints.* Mathlib has `Real.sinc` and maybe a complex version; define locally `csinc z := ∫ s in (-1:ℝ)..1, exp(iπsz)/2`, or `dslope sin 0 (πz)`. `1 + x ≤ exp x` for the product: `Finset.prod_le_prod`, `Real.add_one_le_exp`,
`Real.exp_sum`. Keep the logarithm sums over `Finset.Icc (-N) N \ {0}`; harmonic sums: `harmonic_le_one_add_log`.

## Implementation notes
* `sinc` is `dslope sin 0 (πz)` (`csinc`); its decay for small `|z|` comes from compactness, not from the integral representation. `|sin z| ≤ e^{|Im z|}` is Tau Ceti's `Complex.norm_sin_le_exp_abs_im`.
* `csinc` and the function of `exists_sinc` (M01) are two constructions of the same function: here only growth and decay on `ℂ` are needed, there only membership in `PW_τ`, and M05 does not depend on M01.
* The logarithmic sum is split into `sum_inv_abs_le`, `sum_inv_norm_sub_le` and `sum_far_le`. The hypothesis `γ 0 = 0` of `exists_lagrange` is not needed, because the product does not contain `γ 0`; it stays in the statement, which is frozen.

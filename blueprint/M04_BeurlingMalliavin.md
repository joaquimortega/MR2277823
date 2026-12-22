# M04 — The Beurling–Malliavin density (`BeurlingMalliavin.lean`)

**Paper**: pp. 68–69. **Depends on**: `Defs`, M01, M03. **Used by**: M13. Theorem 2.1 itself (Beurling–Malliavin) is **not** formalized: it is quoted in the paper, and its proof is one of the deepest in the subject.

For `Λ ⊆ (0,∞)`, `S_A = S_A(Λ)`. The paper's size `∑ (b_k - a_k)²/a_k²` is replaced by `∑ (b_k - a_k)²/(1 + a_k)²` (NOTEBOOK).

## 1. The classical density
```lean
/-- `D_BM(Λ) ≥ D̄(Λ)` (p. 68), for sequences without finite accumulation points. -/
theorem classicalDensity_le_bmDensity (hΛ : ∀ r : ℝ, (Λ ∩ Icc (-r) r).Finite) :
    classicalDensity Λ ≤ bmDensity Λ
```
Write `Λ_+ = Λ ∩ (0,∞)`, `Λ_- = -(Λ ∩ (-∞,0))`, `n_±(r) = #(Λ_± ∩ (0, r])` (finite). Then `#(Λ ∩ [-r, r]) ≤ n_+(r) + n_-(r) + 1`.
**Claim**: if `A > 0` and `bmSize(S_A(Λ_+)) < ∞`, then for every `A' > A` eventually `n_+(r) ≤ A' r`. Suppose not: there are arbitrarily large `s` with `n_+(s) > A's`. Let `t > 0`. For such `s > t`
large, `#(Λ_+ ∩ (t, s]) = n_+(s) - n_+(t) > A's - n_+(t) ≥ A(s - t)` as soon as `(A' - A)s ≥ n_+(t)`. So `t ∈ S_A`, for every `t > 0`: `S_A = (0,∞)`, with only one component `(0,∞)`
(`isPreconnected_Ioi.connectedComponentIn`), of infinite `ediam` and `sInf = 0`: the term is `(∞/1)² = ∞`. Contradiction.
Let now `A > D_BM(Λ)` real (if `D_BM = ∞` nothing to prove). There are `A_1, A_2 < A` admissible for `Λ_+`, `Λ_-` (`iInf_lt_iff`), hence `n_±(r) ≤ A r` eventually, and
`#(Λ∩[-r,r])/(2r) ≤ A + 1/(2r)`; so `D̄ ≤ A`. Let `A ↓ D_BM` (`le_of_forall_gt`). The same claim applies to `Λ_-` (state it for an arbitrary locally finite subset of `(0,∞)`).

## 2. Bounded sets and lattices
```lean
/-- Finite sets have density zero. -/
theorem bmDensity_eq_zero_of_finite (hΛ : Λ.Finite) : bmDensity Λ = 0

/-- The lattice `ℤ / D` has density `D`. -/
theorem bmDensity_lattice (hD : 0 < D) :
    bmDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D
```
*Tool*: for `S ⊆ (0, B)` open or not, the components are disjoint intervals in `(0,B)`, so `∑ ediam(I) ≤ B` (`ediam I = volume I` for intervals; the nondegenerate ones are countable; disjoint measurable sets:
`∑ volume ≤ volume (0,B)`; for finite partial sums `measure_biUnion_finset`), and `∑ (ediam I/(1+a))² ≤ B ∑ ediam I ≤ B²`.
The inequality `ediam I ≤ volume I` for order connected `I` is not in Mathlib (compiled by rv1):
```lean
example {I : Set ℝ} (hI : I.OrdConnected) : Metric.ediam I ≤ volume I := by
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  rcases le_total x y with h | h
  · calc edist x y = volume (Icc x y) := by
          rw [Real.volume_Icc, edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
      _ ≤ volume I := measure_mono (hI.out hx hy)
  · calc edist x y = volume (Icc y x) := by
          rw [Real.volume_Icc, edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
      _ ≤ volume I := measure_mono (hI.out hy hx)
```
*Finite `Λ`*: `S_A(Λ_±) ⊆ (0, max Λ_±)` for every `A > 0` (a `t ≥ max` has no points to its right, and `0 < 0` is false). So the size is finite for all `A > 0` and the density is
`inf_{A>0} ofReal A = 0`. (If `Λ_± = ∅`, `S_A = ∅`, size `0`.)
*Lattice*: `Λ_+ = {k/D : k ≥ 1}` and `Λ_- = Λ_+`. **`≥`**: section 1 (the lattice is locally finite) and `classicalDensity = D` (`abs_ncard_lattice_sub_le`, or a direct count).
**`≤`**: let `A > D`. If `t ∈ S_A(Λ_+)` and `p = k/D` is the smallest lattice point `> t`, let `s > t` be as in the definition. `(t, s]` contains `m + 1 ≥ 1` points of the lattice, the last being
`p + m/D ≤ s`: `m + 1 > A(s - t) ≥ A(p - t) + Am/D ≥ A(p - t) + m`. So `A(p - t) < 1`: `t ∈ (p - 1/A, p)`. In particular `t` is not a lattice point, and `S_A ⊆ ⋃_{k≥1} (k/D - 1/A, k/D)`, disjoint since
`1/A < 1/D`. A component `I` of `S_A` is a preconnected set that avoids the points `k/D`, so it is inside one `((k-1)/D, k/D)` and then inside `(k/D - 1/A, k/D)`; the map `I ↦ k` is injective on components
(if two components are in the same `(k/D - 1/A, k/D)`: this set is contained in `S_A`, take `s = k/D`, and is connected, so it lies in one component; if one prefers not to use this, bound the sum of the components in one cell by the tool above).
Term: `ediam I ≤ 1/A`, `sInf I ≥ k/D - 1/A > 0` for `k ≥ 1`, and `1 + sInf I ≥ 1 + (k-1)/D`: `∑_k (1/A)²/(1 + (k-1)/D)² < ∞`. So `D_BM ≤ A` for all `A > D`.

## 3. The printed definition
```lean
/-- With the denominators `a_k²` of the printed definition Theorem 2.1 fails: a sequence that is not
a uniqueness set can have an arbitrarily large density, because of one point near the origin. -/
theorem bmDensityPosPrinted_counterexample (hτ : 0 < τ) (M : ℝ) :
    ∃ Λ : Set ℝ, Λ ⊆ Ioi 0 ∧ Λ.Infinite ∧ IsSeparatedReal Λ ∧ ¬ IsUniquenessPW τ Λ ∧
      ENNReal.ofReal M < bmDensityPosPrinted Λ
```
Choose a natural number `N ≥ 1` with `1/N ≤ τ`, and `x ∈ (0, 1)` with `1/x > max(M, 0)`. `Λ = {x} ∪ {kN : k ≥ 2}`. It is infinite, separated (`≥ min(1, N)`) and positive.
*Not a uniqueness set*: `f(z) = (z - x) · sin(πz/N)/(z (z - N))` extends to an entire function of type `π/N ≤ πτ`, square integrable on `ℝ` (`O(1/|x|)` at infinity), zero at `x` and at `kN`, `k ≠ 0, 1`, not zero. In
Lean: start from the function `s` of `exists_sinc` (M01) for `PW_{1/N}`, which vanishes at `kN`, `k ≠ 0`, and move the zero `N` to `x` with `MemPW.exists_replace_zero`.
*Printed density*: let `0 < A < 1/x`. For every `t ∈ (0, x)`, `#(Λ ∩ (t, x]) = 1 > A(x - t)`; so `(0, x) ⊆ S_A`, and the component of `S_A` that contains `(0, x)` has `sInf = 0` and `ediam ≥ x > 0`: its term is
`(ediam/0)² = ∞`. Hence no `A < 1/x` is admissible and `bmDensityPosPrinted Λ ≥ ofReal(1/x) > ofReal M`.

## Implementation notes
* For the lattice and `A > D` the components of `S_A` are computed (`connectedComponentIn_eq_cell`): they are the cells `(k/D - 1/A, k/D)`. So the injectivity of the map from components to cells needs no separate argument.
* As the text says, Theorem 2.1 is not formalized.

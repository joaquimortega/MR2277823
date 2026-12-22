# M02 — Three lemmas on Hilbert spaces (`HilbertLemmas.lean`)

**Depends on**: Mathlib only. **Used by**: M06, M08. Not in the paper: tools for the proofs of Theorems 2.2 and 2.3, which it quotes.

## 1. Compactness
```lean
/-- If the finite subproblems of `⟪k i, f⟫ = a i` have solutions with `‖f‖ ≤ C`, then so has the
whole problem. -/
theorem exists_forall_inner_eq [CompleteSpace H] (k : ι → H) (a : ι → ℂ) {C : ℝ}
    (h : ∀ S : Finset ι, ∃ f : H, ‖f‖ ≤ C ∧ ∀ i ∈ S, ⟪k i, f⟫_ℂ = a i) :
    ∃ f : H, ‖f‖ ≤ C ∧ ∀ i, ⟪k i, f⟫_ℂ = a i
```
For `S` finite let `K_S = {f : ‖f‖ ≤ C, ⟪k i, f⟫ = a i ∀ i ∈ S}`: nonempty by hypothesis, decreasing in `S`. The closed ball is weakly compact and `f ↦ ⟪k i, f⟫` is weakly continuous, so
`⋂_S K_S ≠ ∅`. In Lean: transport to the dual by `InnerProductSpace.toDual ℂ H` (conjugate linear isometry onto; surjective since `H` is complete) and use `WeakDual.isCompact_closedBall`: the
unknown is `ℓ = ⟪f, ·⟫`, with conditions `ℓ (k i) = conj (a i)`, closed in the weak-* topology (`WeakDual.eval_continuous`). `IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed`.

## 2. Comparison for interpolation
```lean
/-- Comparison for interpolation: if the `k i`, `i ∈ S`, have a biorthogonal system bounded by `C`
and are at distance at most `ε` from the span of the orthonormal vectors `e γ`, `γ ∈ J`, then
`#S (1 - C ε) ≤ #J`. -/
theorem card_mul_le_of_biorthogonal [DecidableEq ι] {e : κ → H} (he : Orthonormal ℂ e)
    {S : Finset ι} {J : Finset κ} {k F : ι → H} {C ε : ℝ} (hF : ∀ i ∈ S, ‖F i‖ ≤ C)
    (hkF : ∀ i ∈ S, ∀ j ∈ S, ⟪k i, F j⟫_ℂ = if i = j then 1 else 0)
    (hε : ∀ i ∈ S, ‖k i - ∑ γ ∈ J, ⟪e γ, k i⟫_ℂ • e γ‖ ≤ ε) :
    (S.card : ℝ) * (1 - C * ε) ≤ J.card
```
If `S = ∅` the claim is `0 ≤ #J`. Otherwise `C ≥ 0` and `ε ≥ 0`. Let `V = span{k_i : i ∈ S}` (finite dimensional), `P` the orthogonal projection onto `V`, `f_j = P F_j`. Then
`⟪k_i, f_j⟫ = ⟪P k_i, F_j⟫ = δ_ij` and `‖f_j‖ ≤ C`.
(a) *`P g = ∑_{i∈S} ⟪k_i, g⟫ f_i` for all `g`*: both sides are in `V` and have the same inner products with every `k_j`; a vector of `V` orthogonal to all `k_j` is `0`.
(b) For `i ∈ S`: `1 = ⟪k_i, f_i⟫ = ⟪k_i - ∑_{γ∈J}⟪e_γ,k_i⟫e_γ, f_i⟫ + ∑_{γ∈J} conj⟪e_γ,k_i⟫ ⟪e_γ, f_i⟫`; the first term has modulus `≤ εC`.
(c) Sum over `i`: `∑_{i}∑_{γ∈J} ⟪k_i, e_γ⟫⟪e_γ, f_i⟫ = ∑_{γ∈J} ⟪e_γ, P e_γ⟫` by (a) with `g = e_γ`, and each term is `‖P e_γ‖² ≤ 1`.
Hence `#S ≤ #S·Cε + #J`. ∎

## 3. Comparison for sampling
```lean
/-- Comparison for sampling: if every `g` with `‖g‖ ≤ 1` orthogonal to the `k i`, `i ∈ S`, satisfies
`|⟪e γ, g⟫| ≤ ε` for `γ ∈ J`, where the `e γ` are orthonormal, then `#J (1 - ε²) ≤ #S`. -/
theorem card_mul_le_of_forall_orthogonal {e : κ → H} (he : Orthonormal ℂ e) {S : Finset ι}
    {J : Finset κ} {k : ι → H} {ε : ℝ}
    (h : ∀ γ ∈ J, ∀ g : H, ‖g‖ ≤ 1 → (∀ i ∈ S, ⟪k i, g⟫_ℂ = 0) → ‖⟪e γ, g⟫_ℂ‖ ≤ ε) :
    (J.card : ℝ) * (1 - ε ^ 2) ≤ S.card
```
Let `V`, `P` be as before, and for `γ ∈ J` let `q = e_γ - P e_γ ⟂ V`. If `q ≠ 0`, `g = q/‖q‖` satisfies the hypotheses and `⟪e_γ, g⟫ = ⟪q, q⟫/‖q‖ = ‖q‖`, so `‖q‖ ≤ ε`; if `q = 0`, `ε ≥ 0`
from `g = 0`, so in all cases `‖q‖² ≤ ε²` and `‖P e_γ‖² = 1 - ‖q‖² ≥ 1 - ε²`. Let `(v_m)` be an orthonormal basis of `V` (`stdOrthonormalBasis`), with `dim V ≤ #S`
(`finrank_span_finset_le_card`). `∑_{γ∈J}‖P e_γ‖² = ∑_m ∑_{γ∈J} |⟪v_m, e_γ⟫|² ≤ ∑_m ‖v_m‖² = dim V` by Bessel (`Orthonormal.sum_inner_products_le`). ∎ (`J = ∅` is trivial.)

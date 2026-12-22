# M03 — The Beurling–Nyquist densities (`NyquistDensity.lean`)

**Paper**: p. 69. **Depends on**: `Defs`. **Used by**: M04, M06, M07, M08, M13.

Notation: `n(x, r) = #(Λ ∩ (x, x + r)) ∈ [0, ∞]`, `m(r) = inf_x n(x, r)`, `M(r) = sup_x n(x, r)`; `lowerCount Λ r = m(r)/r`, `upperCount Λ r = M(r)/r` for `r > 0` (division by the constant
`ofReal r ∈ (0, ∞)` commutes with `⨅`, `⨆`: `ENNReal.iInf_div`-type lemmas, `ENNReal.iSup_div`).

## 1. The extrema are attained, the limits exist
```lean
/-- The infimum in `lowerCount` is a minimum. -/
theorem exists_eq_lowerCount (Λ : Set ℝ) (r : ℝ) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = lowerCount Λ r

/-- For a separated sequence the supremum in `upperCount` is a maximum. -/
theorem exists_eq_upperCount (hΛ : IsSeparatedReal Λ) (r : ℝ) :
    ∃ x : ℝ, ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) / ENNReal.ofReal r = upperCount Λ r

/-- The limit in the definition of `D⁻_BN` exists. -/
theorem tendsto_lowerCount (Λ : Set ℝ) :
    Tendsto (lowerCount Λ) atTop (𝓝 (bnLowerDensity Λ))

/-- The limit in the definition of `D⁺_BN` exists. -/
theorem tendsto_upperCount (Λ : Set ℝ) :
    Tendsto (upperCount Λ) atTop (𝓝 (bnUpperDensity Λ))

theorem bnLowerDensity_le_bnUpperDensity (Λ : Set ℝ) : bnLowerDensity Λ ≤ bnUpperDensity Λ

theorem bnUpperDensity_lt_top (hΛ : IsSeparatedReal Λ) : bnUpperDensity Λ < ∞
```

* A nonempty set of elements of `ℕ∞` has a minimum (well-founded order): `exists_eq_lowerCount`, for every `r` (if `r ≤ 0` the interval is empty, all terms are `0/0 = 0`).
  If `Λ` is `δ`-separated, `n(x, r) ≤ r/δ + 1`, so the values are bounded natural numbers and the maximum exists.
* *Lower limit*. `m` is nondecreasing, and `m(r + s) ≥ m(r) + m(s)` since `(x, x+r)` and `(x+r, x+r+s)` are disjoint subsets of `(x, x+r+s)`. So `m(kr) ≥ k m(r)`. Fix `r₀ > 0`. For
  `r ≥ r₀`, `k = ⌊r/r₀⌋`: `m(r)/r ≥ k m(r₀)/((k+1) r₀) = (k/(k+1)) · m(r₀)/r₀`, and `k → ∞`. Hence `liminf m(r)/r ≥ m(r₀)/r₀` for every `r₀ > 0`, so
  `liminf ≥ sup_{r₀>0} m(r₀)/r₀ ≥ limsup`. (`tendsto_of_le_liminf_of_limsup_le`; also valid if `m(r₀) = ∞`, no separation needed.)
* *Upper limit*. `M` is nondecreasing and `M(r+s) ≤ M(r) + M(s) + 1` (the point `x + r`). So `M(kr₀) ≤ k(M(r₀) + 1)`; for `r ≤ k r₀`, `k = ⌈r/r₀⌉ ≤ r/r₀ + 1`,
  `M(r)/r ≤ (1/r₀ + 1/r)(M(r₀) + 1)`. So `limsup M(r)/r ≤ (M(r₀) + 1)/r₀` for all `r₀`; taking the lower limit as `r₀ → ∞` (`1/r₀ → 0`), `limsup ≤ liminf`.
* `bnLower ≤ bnUpper`: `lowerCount ≤ upperCount` pointwise, `liminf ≤ limsup`. `bnUpper < ∞`: `M(r)/r ≤ 1/δ + 1/r`.

## 2. Densities from bounds, lattices
```lean
/-- An upper bound for the counts gives an upper bound for `D⁺_BN`. -/
theorem bnUpperDensity_le_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞) ≤ ENNReal.ofReal (D * r + C)) :
    bnUpperDensity Λ ≤ ENNReal.ofReal D

/-- A lower bound for the counts gives a lower bound for `D⁻_BN`. -/
theorem le_bnLowerDensity_of_forall {C : ℝ}
    (h : ∀ x r : ℝ, 0 < r → ENNReal.ofReal (D * r - C) ≤ ((Λ ∩ Ioo x (r + x)).encard : ℝ≥0∞)) :
    ENNReal.ofReal D ≤ bnLowerDensity Λ

/-- The number of points of the lattice `ℤ / D` in an interval. -/
theorem abs_ncard_lattice_sub_le (hD : 0 < D) (hr : 0 < r) (x : ℝ) :
    |((range fun k : ℤ ↦ (k : ℝ) / D) ∩ Ioo x (r + x)).ncard - D * r| ≤ 1

theorem isSeparatedReal_lattice (hD : 0 < D) :
    IsSeparatedReal (range fun k : ℤ ↦ (k : ℝ) / D)

/-- The lattice `ℤ / D` has density `D`. -/
theorem bnDensity_lattice (hD : 0 < D) :
    bnLowerDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D ∧
      bnUpperDensity (range fun k : ℤ ↦ (k : ℝ) / D) = ENNReal.ofReal D
```

* `upperCount Λ r ≤ ofReal(D r + C)/ofReal r = ofReal(D + C/r) → ofReal D`; the same from below. (`ENNReal.ofReal_div_of_pos`, continuity of `ofReal`.)
* An open interval of length `ℓ = Dr` contains at least `ℓ - 1` and at most `ℓ + 1` integers: they are the integers of `(Dx, Dx + ℓ)`, `⌊Dx⌋+1, …, ⌈Dx+ℓ⌉-1`
  (`Int.card_Ioo_of…`; write the set as the image of `Finset.Ioo` by the injective `k ↦ k/D`). The separation constant is `1/D`. `bnDensity_lattice` follows from the two bounds and
  `bnLower ≤ bnUpper`.

## 3. Comparison with a lattice
```lean
/-- If `D⁺_BN(Λ) < D`, then, seen from each of its points `b`, the sequence is contained in a
sequence `γ` at bounded distance from the lattice `ℤ / D`, with `γ 0 = 0` and no other point near
`0`. -/
theorem exists_enumeration_of_bnUpperDensity_lt (hΛ : IsSeparatedReal Λ)
    (h : bnUpperDensity Λ < ENNReal.ofReal D) :
    ∃ L δ : ℝ, 0 ≤ L ∧ 0 < δ ∧ ∀ b ∈ Λ, ∃ γ : ℤ → ℝ, γ 0 = 0 ∧ (∀ k, |γ k - k / D| ≤ L) ∧
      (∀ k, k ≠ 0 → δ ≤ |γ k|) ∧ ∀ a ∈ Λ, a ≠ b → ∃ k, k ≠ 0 ∧ γ k = a - b

/-- If `D < D⁻_BN(Λ)`, then, seen from any point `x`, the sequence contains a sequence `γ` at
bounded distance from the lattice `ℤ / D`. -/
theorem exists_enumeration_of_lt_bnLowerDensity (hD : 0 < D)
    (h : ENNReal.ofReal D < bnLowerDensity Λ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : ℝ, ∃ γ : ℤ → ℝ, Function.Injective γ ∧ (∀ k, x + γ k ∈ Λ) ∧
      ∀ k, |γ k - k / D| ≤ L
```

*First statement.* `D > 0` by `ENNReal.ofReal_pos.1 (bot_le.trans_lt h)`. Choose `D''` with `D⁺ < D'' < D` (if `D⁺ < D`; `D'' > 0`). For `r` large every open interval of length `2r`… simpler: for `r ≥ r₀`, `n(x, r) ≤ D'' r` for all `x`; a half-open
interval `[c, c + r)` contains at most one more point than `(c, c+r)`, so at most `D''r + 1` points, and `D''r + 1 ≤ Dr` for `r ≥ 1/(D - D'')`. Take a natural number `M ≥ 1` with `r = M/D`
satisfying all this. So **every `[c, c + r)` contains at most `M` points of `Λ`**.
Let `b ∈ Λ`, `Λ_b = Λ - b ∋ 0`, and `I_j = [jr, (j+1)r)`, `j ∈ ℤ`. Each `k ∈ ℤ` is uniquely `k = jM + i`, `0 ≤ i < M` (`Int.ediv`, `Int.emod`), and `k/D ∈ I_j`. For each `j` choose a map
`σ_j : {0, …, M-1} → I_j` whose range contains `Λ_b ∩ I_j` (at most `M` points), all other values being equal to the midpoint `(j + 1/2) r`; for `j = 0` choose `σ_0(0) = 0`. Put
`γ(jM + i) = σ_j(i)`. Then `γ(0) = 0`; `|γ_k - k/D| ≤ r = L`, both in `I_j`; every `a - b ≠ 0` is some `γ_k`, and `k ≠ 0` since `γ_0 = 0`. It remains `|γ_k| ≥ δ` for `k ≠ 0`: `γ_k` is a
midpoint (`|γ_k| ≥ r/2`), or a point `a - b ≠ 0` of `Λ_b` (`≥` the separation constant), but `0` must not be repeated: require that `σ_0` takes the value `0` only at `i = 0`. With
`δ = min(r/2, δ_Λ)`. To construct `σ_j`: a finite set `A` with `#A ≤ M` is the range of the first `#A` values of an enumeration (`Finset.equivFin`), and the other indices get the midpoint; for
`j = 0` enumerate `A \ {0}` on `{1, …}`.
*Lean hint*: avoid choosing `σ_j` with dependent types: state a lemma "for `A : Finset ℝ`, `A.card ≤ M`, `p : ℝ` there is `σ : ℕ → ℝ` with `A ⊆ σ '' {i < M}`, `σ i ∈ A ∪ {p}`", and a second one for
`j = 0` with `σ 0 = 0` and `σ i ≠ 0` for `0 < i`. `L ≥ 0` is clear.

*Second statement.* Choose `D < D'' < D⁻`; for `r` large `n(x, r) ≥ D''r ≥ Dr` for all `x`. Take `r = M/D`, so every `(c, c + r)` contains at least `M` points of `Λ` (possibly infinitely many).
For `x ∈ ℝ` and `j ∈ ℤ` choose an injective `σ_j : {i < M} → (Λ - x) ∩ (jr, (j+1)r)` (`Set.exists_subset_encard_eq`, or `Set.Infinite`/`Finset.exists_subset_card_eq`) and
`γ(jM + i) = σ_j(i)`. `γ` is injective, because the intervals are disjoint and `σ_j` is injective; `|γ_k - k/D| ≤ r = L`.

## Implementation notes
* The enumeration of the first statement of section 3 is split: `exists_forall_encard_Ico_le` (a cell length `M/D` such that every cell has at most `M` points) and `exists_fill_cell` (the enumeration of one cell).
* `exists_finset_lattice_Ioo` (the lattice points of an interval as a finite set, with their number up to `1`), `tendsto_ofReal_add_mul_inv` and `bnUpperDensity_insert_le` (one more point does not change the bound of the upper density) are stated here because M04, M06 and M08 use them.

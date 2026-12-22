# M13 — Theorem 3.2 and the constants of Theorems 2.1–2.3 (`Main.lean`)

**Paper**: Theorem 3.2, p. 74, and the statements of pp. 68–70. **Depends on**: M01, M03, M04, M06; `HMD.theorem3_1`.

```lean
/-- **Theorem 3.2** (Ortega-Cerdà, Seip). For a separated sequence `Λ` in `𝔻`,
`D⁻_S(Λ) = D⁻_h(Λ)` and `D⁺_S(Λ) = D⁺_h(Λ)`. -/
theorem theorem3_2 {Λ : Set ℂ} (hΛ : HMD.IsSeparatedSeq Λ) :
    HMD.lowerDensity Λ = HMD.lowerHarmonicDensity Λ ∧
      HMD.upperDensity Λ = HMD.upperHarmonicDensity Λ

/-- The densities defined by harmonic measure are positive when `Λ` is uniformly dense (p. 74). -/
theorem harmonicDensity_pos {Λ : Set ℂ} (hΛ : HMD.IsUniformlyDense Λ) :
    0 < HMD.lowerHarmonicDensity Λ ∧ 0 < HMD.upperHarmonicDensity Λ
```
`theorem3_2` is `HMD.theorem3_1`, the main theorem of the companion formalization of Ortega-Cerdà–Seip (2004). *Positivity*: `HMD.lowerDensity_pos_iff` gives `0 < D⁻_S = D⁻_h`, and `D⁻_S ≤ D⁺_S = D⁺_h` (`HMD.lowerDensity_le_upperDensity`).

```lean
/-- The second half of Theorem 2.1 is false with the printed definition of `PW_τ`: there is a
uniqueness set with `D_BM(Λ) < 2τ`. -/
theorem theorem2_1_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsUniquenessPW (τ / Real.pi) Λ ∧
      bmDensity Λ < ENNReal.ofReal (2 * τ)

/-- The second half of Theorem 2.2 is false with the printed definition of `PW_τ`: there is a
sampling sequence with `D⁻_BN(Λ) < τ`. -/
theorem theorem2_2_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ IsSamplingPW (τ / Real.pi) Λ ∧
      bnLowerDensity Λ < ENNReal.ofReal τ

/-- The first half of Theorem 2.3 is false with the printed definition of `PW_τ`: there is a
sequence with `D⁺_BN(Λ) < τ` that is not interpolating. -/
theorem theorem2_3_printed_false (hτ : 0 < τ) :
    ∃ Λ : Set ℝ, IsSeparatedReal Λ ∧ bnUpperDensity Λ < ENNReal.ofReal τ ∧
      ¬ IsInterpolatingPW (τ / Real.pi) Λ
```
In the printed normalization `|f(z)| ≤ Ce^{τ|Im z|}`, so the space is our `PW_{τ/π}`, whose critical density is `d := τ/π < τ`. Let `Λ_D = ℤ/D`.
* *2.1*: `Λ_d`. If `f ∈ PW_{τ/π}` vanishes on `Λ_d`, `MemPW.tsum_lattice` (with `d ≥ τ/π`) gives `∫|f|² = 0`, so `f = 0` on `ℝ` (continuity) and `f = 0` (identity theorem; or `isUniquenessPW_of_accPt` with `Λ = ℝ`). `D_BM(Λ_d) = d < 2τ` (`bmDensity_lattice`).
* *2.2*: `Λ_d` is sampling for `PW_{τ/π}` by `MemPW.tsum_lattice` (constant `max(d, 1/d)`), and `D⁻_BN(Λ_d) = d < τ` (`bnDensity_lattice`).
* *2.3*: `Λ_D` with `τ/π < D < τ`: `D⁺_BN = D < τ`, and it is not interpolating for `PW_{τ/π}`, by `bnUpperDensity_le_of_isInterpolatingPW`.

## Implementation notes
The lattice examples use `injective_intCast_div` and `isSeparatedReal_lattice` (M03) and `MemPW.tsum_lattice` (M01). That the lattice `ℤ/d` is a uniqueness set for `PW_d` is proved from the Parseval identity, and does not use Theorem 2.1.

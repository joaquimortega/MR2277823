## Quality pass (Tau Ceti filters)

Final pass (December 2026) on the finished formalization, with the criteria of the companion projects
`../MR2086705/blueprint/QUALITY_PASS.md` and `../MR2036925/blueprint/QUALITY_PASS.md`. It started at
commit `6e5a5ad`, on branch `impl/qp`; `main` was merged during the pass (`ae7b895`), when `Entropy`
and `Korenblum` were finished. The vendored folders `HarmonicMeasureDensities/` and
`InterpolationConstant/` and the frozen `Defs.lean` were not edited.

Mechanical checks on the final tree:

* `grep` finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint`, `maxHeartbeats`,
  `have _ :=` or `(_h` in `DensitiesHarmonicMeasure/`.
* The axioms of all 22 main theorems are `propext`, `Classical.choice` and `Quot.sound`
  (`#print axioms`).
* `scripts/lbuild DensitiesHarmonicMeasure`: 0 errors, 0 warnings.
* `#lint in DensitiesHarmonicMeasure` (14 linters): 0 errors in 297 declarations, plus 226
  automatically generated ones.
* `linter.flexible`, run on a copy of every file except `Defs.lean`, gives no warning. (Each copy ended
  with a deliberate violation, and the linter reported it.) Afterwards only `classical`s and imports were
  removed; the five files where a `classical` was removed were checked again.
* 16 files, 7412 lines (7603 after the merge of `main`). No line is longer than 100 characters. The
  longest file is `Korenblum.lean`; the longest declaration is `exists_sum_log_le_entropy`, 102 lines.
* `scripts/check_binders.py`: 0 binders to review.
* `scripts/check_statements.py scaffold-reviewed .`: no statement changed.
* `scripts/extract_statements.py` regenerates `comparator/statements.lean` byte for byte: the 22 main
  statements and their docstrings are the same.

After the pass one module was added, `PaleyWienerConverse.lean`, because the kernel check of `lake comparator` did not finish within 18 GB of memory: one lemma of Tau Ceti used by its Paley–Wiener theorem,
`TauCeti.Contour.Cycle.isLocallyConstant_windingNumber`, exceeds the default budget of the kernel when it is checked again. The other declarations are cheap. The new module proves the theorem without it. The checks above
(build, `#lint`, axioms, statements, binders) were repeated on the tree with this module (17 files, 7664 lines), and `lake comparator` was run on it: see `comparator/last_run.log`.

### Q1–Q6

- **Q1, library duplicates: changed.** Now taken from the library:
  - Lagrange: `norm_sin_le_exp` is Tau Ceti's `Complex.norm_sin_le_exp_abs_im`;
  - PaleyWiener, Bernstein: a function that vanishes on a set of real numbers with an accumulation point
    is zero by Tau Ceti's `DifferentiableOn.eqOn_of_frequently_ofReal_eq`;
  - Bergman: the derivative of `mob b` and its Jacobian come from `hasDerivAt_unitDiscMoebiusFormula` and
    `ContinuousLinearMap.det_restrictScalars_smulRight_one`, the circle average over `(-π, π)` from
    `circleAverage_eq_integral_neg_pi_pi` (Tau Ceti), and `mob b 0 = b` is `HMD.mob_zero`;
  - Entropy: chord lengths from Tau Ceti's `dist_circleMap_eq_two_mul_abs_sin`, injectivity on a period
    from Mathlib's `eq_of_circleMap_eq`;
  - Korenblum: the division by finitely many zeros is Tau Ceti's `AnalyticOnNhd.exists_eq_prod_pow_smul`
    (it was an induction with `dslope`); `|1 - ā ζ| = |ζ - a|` on the circle follows from
    `Complex.norm_one_sub_conj_mul`.

  Kept: `integral_abs_sin` (Tau Ceti has `integral_abs_sin_add_two_pi`, in a module that is not compiled
  here), `log_factorial_le`, the complex `csinc`, `exists_tendsto_inner`, `sum_natAbs_le`,
  `min_rpow_mul_le_rpow`: no library lemma was found.

  Search: by keyword, in the names of the declarations of Mathlib and of the compiled modules of Tau Ceti.
  `exact?` was not run, so a duplicate with an unexpected name may remain.
- **Q2, project duplicates: changed.** Now one public copy, in the lowest module:
  - `Separated.lean` (new): points in an interval, countability, one more point and disjoint intervals for
    separated sets (before in NyquistDensity, Interpolation and Sampling, and inline in PaleyWiener);
  - `Holomorphic.lean` (new): the mean value bound of `|f|²` (PaleyWiener and Bergman) and Jensen's
    formula as an inequality for a finite set of zeros (Bernstein and Bergman);
  - NyquistDensity: `exists_finset_lattice_Ioo` (the lattice count, in Interpolation and Sampling),
    `injective_intCast_div`, `tendsto_ofReal_add_mul_inv`, `bnUpperDensity_insert_le`;
  - PaleyWiener: `pwFun_evalVec`, `norm_inner_smul_evalVec`, `MemPW.lintegral_ne_top`; `exists_sinc` now
    follows from `pwFun_evalVec`;
  - Entropy: `exists_eq_add_zsmul_two_pi` and `exp_arg_mul_I` (arguments of points of the circle, written
    out four times in Entropy and Korenblum);
  - Korenblum (private): the distance to the nearest point of the circle, the Lipschitz bound of `d(·, E)`,
    the value and the sign of the Poisson kernel on the circle.

  Two constructions of the function sinc remain on purpose: `csinc` (Lagrange) is used for its growth on
  `ℂ`, `exists_sinc` (PaleyWiener) for its membership in `PW_τ`.
- **Q3, hypotheses and imports: changed.** `γ 0 = 0` was dropped from the private `exists_lagrange_one`.
  It is also redundant in `exists_lagrange`, whose statement is frozen (open point). The
  unused-variables linter and `unusedArguments` are silent. Each remaining `classical` was tested by
  deletion: seven were needless and were removed, six are needed. Each import of a project, vendored or
  Tau Ceti module was removed in turn and the file elaborated again: seven redundant ones were removed
  (one in Bergman, two in Korenblum, four in Main). Whether each hypothesis could be weakened, and whether
  each `open` is needed, was not tested systematically.
- **Q4, proofs: changed.** After the merge 16 declarations had more than 100 lines, the longest 193; now
  only one has (102). The new helpers are listed below. No private declaration is unused.
- **Q5, names and docstrings: changed.** Every declaration, private ones included, has a docstring (30 had
  none after the merge). "Implementation notes" are in the module docstrings of PaleyWiener,
  BeurlingMalliavin, Lagrange, Interpolation, Bernstein, Sampling, Bergman, Entropy, Korenblum and
  GarnettGehringJones.
- **Q6, blueprint: changed.** All of M01–M13 have implementation notes. The Lean statements quoted there
  were compared with the code by script, and one was wrong: `le_of_forall_exists_zeros` (M07) needs
  `0 ≤ t`. The names in the notes were compared too. The dependencies and the module table of `README.md`
  were updated. The plans above the notes are the original ones and still mention alternatives and library
  lemmas that were not used.

### Changes of declarations

No declaration of the scaffold changed.

| Module | Removed (all private) | New helpers from the splits (all private) |
|---|---|---|
| NyquistDensity | `encard_inter_Ioo_le` | `exists_pos_nat_le_div`, `exists_forall_encard_Ico_le`, `exists_fill_cell` |
| BeurlingMalliavin | – | `posLattice`, `cell`, `div_lt_cell_left`, `cell_subset_bmSet`, `mem_cell_of_mem_bmSet`, `connectedComponentIn_eq_cell`, `sq_ediam_cell_div_le` |
| Lagrange | `norm_sin_le_exp` | `natCast_natAbs`, `sum_inv_abs_le`, `sum_inv_norm_sub_le`, `sum_far_le`, `norm_factor_div_le`, `norm_prod_mul_quotient_le`, `norm_csinc_mul_le` |
| Interpolation | `injOn_floor_div`, `finite_inter_Ioo_of_separated` | `weight` and two lemmas on it, `exists_lagrange_family`, `sq_norm_inner_latticeBasis_le`, `norm_evalVec_sub_sum_le` |
| Bernstein | – | `exists_normalized` |
| Sampling | `injOn_floor_of_separated`, `card_le_of_separated`, `countable_of_separated`, `norm_evalVec_sub_le` | `exists_norm_evalVec_sub_le`, `lintegral_enorm_sq_add_right`, `exists_tendsto_translate`, `tendsto_setLIntegral_tail`, `tsum_enorm_sq_sub_le` |
| Bergman | – | `mobDeriv`, `hasFDerivWithinAt_mob`, `det_mobDeriv`, `exists_lintegral_circleMap_le` |
| Entropy | – | `log_two_div_infDist_nonneg`, `setLIntegral_le_sum_arcs`, `setLIntegral_arc_le` |
| Korenblum | `norm_one_sub_conj_mul` | `growthDensity`, `coneSet`, `coneInt` and five lemmas on them; `isOpen_petal`, `one_sub_norm_eq_of_mem_frontier_petal`, `petal_subset_closedBall`, `zero_mem_petal`; `half_le_rho`, `green_le_div`, `log_norm_apply_zero_le`, `mul_log_one_div_le_of_mem_frontier_petal`, `exists_pos_forall_le_one_sub_norm` |
| GarnettGehringJones | – | `exists_outer_solution_ge`, `sum_green_le_mul_one_sub` |

### Candidates for the library

General-purpose lemmas proved here that could go to a common library. Those marked (p) are private.
That they are missing from Mathlib and Tau Ceti was only checked by keyword.

| Name | File | Statement |
|---|---|---|
| `sum_log_add_le_circleAverage` | Holomorphic | Jensen's inequality for a finite set `Z` of zeros in `\|z\| ≤ r`: `∑_Z log(r/\|u\|) + log\|f(0)\|` is at most the mean of `log\|f\|` on `\|z\| = r` |
| `enorm_sq_le_setLIntegral_ball` | Holomorphic | `\|f(z)\|² ≤ (πδ²)⁻¹ ∫_{B(z,δ)} \|f\|²` for `f` analytic near the closed disk, in `ℝ≥0∞` |
| `enorm_sq_eq_ofReal` | Holomorphic | `‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2)` in a seminormed group |
| `exists_tendsto_inner` | HilbertLemmas | a bounded family in a Hilbert space converges weakly along any ultrafilter, with the same bound |
| `exists_forall_inner_eq` | HilbertLemmas | a moment problem `⟪k i, f⟫ = a i` is solvable with `‖f‖ ≤ C` if all its finite subproblems are |
| `card_mul_le_of_biorthogonal` | HilbertLemmas | Ramanathan–Steger comparison: vectors with a biorthogonal system bounded by `C`, `ε`-close to the span of `J` orthonormal vectors, satisfy `#S (1 - Cε) ≤ #J` |
| `card_mul_le_of_forall_orthogonal` | HilbertLemmas | the dual comparison: `#J (1 - ε²) ≤ #S` |
| `norm_le_of_forall_real_le` | PaleyWiener | `\|f(z)\| ≤ C e^{t\|Im z\|}` and `\|f\| ≤ M` on `ℝ` give `\|f(z)\| ≤ M e^{t\|Im z\|}` |
| `exists_latticeBasis`, `MemPW.tsum_lattice` | PaleyWiener | the exponentials of a lattice are a Hilbert basis of `L²(-πτ, πτ)`; `∑\|f(k/d)\|² = d ∫\|f\|²` on `PW_τ`, `d ≥ τ` |
| `exists_local_majorant` | PaleyWiener | `\|f(a)\|² ≤ ∫_{a-δ}^{a+δ} W` with `∫W ≤ C ∫\|f\|²`, for `f ∈ PW_τ` (Plancherel–Pólya type) |
| `injOn_floor_of_separated`, `encard_inter_Icc_le_of_separated`, `pairwiseDisjoint_Ioo_of_separated`, `sum_setLIntegral_Ioo_le_of_separated` | Separated | a `δ`-separated set of reals has at most `⌊r/δ⌋ + 1` points in an interval of length `r`, and disjoint `δ/2`-neighbourhoods |
| `exists_finset_lattice_Ioo` | NyquistDensity | the points of `ℤ/D` in an open interval of length `r` are finitely many, and their number differs from `Dr` by at most `1` |
| `exists_lagrange` | Lagrange | Lagrange functions of type `π(D+ε)`, decaying like `\|x\|⁻²`, for sequences at bounded distance from `ℤ/D`, with uniform constants |
| `sum_natAbs_le` (p) | Lagrange | `∑_{k∈T} f(\|k\|) ≤ 2 ∑_{n∈I} f(n)` for `f ≥ 0`, `T ⊂ ℤ` with `\|T\| ⊆ I` |
| `sum_inv_sq_le` (p) | Interpolation | `∑ (k-u)⁻² ≤ 4/M` over integers with `\|k-u\| ≥ M ≥ 1` |
| `eq_zero_of_forall_perturbed_lattice` | Bernstein | a function of type `πt`, bounded on `ℝ`, that vanishes on a bounded perturbation of `ℤ/D`, `D > t`, is zero |
| `integral_abs_sin` (p), `circleAverage_add_mul_abs_im` (p) | Bernstein | `∫_0^{2π}\|sin\| = 4`; the mean of `a + b\|Im z\|` on `\|z\| = R` is `a + 2bR/π` |
| `log_factorial_le` (p) | Bernstein | `log n! ≤ n log n - n + log n + 1` for `n ≥ 1` |
| `tendsto_setLIntegral_tail` (p) | Sampling | the integral of an integrable function over `\|y\| > n - δ` tends to `0` |
| `min_rpow_mul_le_rpow` (p) | Bergman | `min(a^e, b^e) x^e ≤ y^e` if `ax ≤ y ≤ bx`, for any real `e` |
| `exists_lintegral_circleMap_le` (p) | Bergman | polar coordinates and Chebyshev: some circle with radius in `(s, R)` has integral at most `(M+1)/(R-s)` if `∫g ≤ M` |
| `exists_eq_add_zsmul_two_pi` | Entropy | `e^{ia} = e^{ib}` for real `a`, `b` gives `a = b + n • 2π` |
| `le_infDist_of_mem_arc` | Entropy | on an arc of the complement of a finite set `E` of the circle, `d(ζ, E) ≥ (2/π) min(θ, ℓ - θ)` |
| `setLIntegral_le_sum_arcs` (p) | Entropy | the integral of a periodic function over a period is at most the sum over the arcs between the points of `E` |
| `integral_log_pi_div_min` (p) | Entropy | `∫_0^ℓ log(π/min(t, ℓ-t)) dt = ℓ(log(2π/ℓ) + 1)` |
| `exists_re_eq_poissonInt` | Korenblum | the Poisson integral of a circle integrable function is the real part of a holomorphic function |
| `le_poissonInt` | Korenblum | if `u ≥ 0`, and `u ≥ m` at almost all points of the circle at distance `≤ 2(1-\|z\|)` from `z`, then `P[u](z) ≥ m/4π` |
| `log_norm_apply_zero_le` (p) | Korenblum | maximum principle for `log\|F\|` with a Poisson integral as majorant on a frontier |
| `ae_of_periodic` (p) | Korenblum | a `2π`-periodic property that holds a.e. on `(0, 2π]` holds a.e. |
| `exists_circleAverage_rpow_sub_le` (p) | Korenblum | the mean of `\|ζ - b\|^{ε-1}` on the circle is finite and does not depend on `b ∈ 𝕋` |
| `green_le_mul_green` | GarnettGehringJones | Harnack for Green functions: `g(b,z) ≤ (δ+c)/(δ-c) g(b,a)` if `ρ(a,z) ≤ c < δ ≤ ρ(a,b)` |
| `isInterpolatingHInf_iff_exists_sum_green_le` | GarnettGehringJones | Carleson's theorem in the disk, for separated sequences, as a uniform bound of the sums of Green functions |

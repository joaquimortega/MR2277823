# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config1.json`–`config5.json` that it is
stated in `DHMSolution` exactly as in `DHMChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../DHMChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (verbatim copies of `HarmonicMeasureDensities/Defs.lean` and `DensitiesHarmonicMeasure/Defs.lean`) and the 22 main statements with `sorry`. Generated. |
| `statements.lean` | The statements, copied verbatim from the project by `../scripts/extract_statements.py`. Generated. |
| `../DHMSolution.lean` | Imports the project. |
| `config1.json`–`config5.json` | Configurations (generated), one for each group of theorems; every one of the 22 theorems is in exactly one. A single run with all the theorems needs more than 12 GB of memory for the kernel check. |
| `last_run.log` | Log of the last run of the five configurations. |

```sh
python3 scripts/extract_statements.py
python3 scripts/make_challenge.py
for i in 1 2 3 4 5; do COMPARATOR_BWRAP=$PWD/scripts/bwrap-pkgs lake comparator --config comparator/config$i.json; done
```

`lake comparator` needs `bubblewrap`. The wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` is a symlink to a directory outside the project.

In the project the two files of definitions are two modules; in `DHMChallenge.lean` they are one. One `run_meta` line between them empties Lean's cache of auxiliary proofs, so that the proofs that Lean
generates and names by itself (such as `DHM.classicalDensity._proof_1`, a proof of `2 ≥ 2` for the numeral `2`) get the same names in both. It changes no definition and no statement.

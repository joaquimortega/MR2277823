# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. For every declaration check: (1) truth as written in Lean
(junk values: log 0, x/0, non-integrable Bochner integrals, ⊤*0, rpow, analyticOrderAt, null sets, z = 0, ζ = z, degenerate ε, p = 1); try to build
counterexamples, use numerics; (2) faithfulness to the printed paper; (3) minimal hypotheses; (4) completeness of the written proof for
a literal implementer, library names exist; (5) interfaces between modules agree, no duplicates; (6) NOTEBOOK candidates against the PDF.
Write `reviews/rvN_….md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason, exact proposed fix). Commit only it.
Final message: verdicts, blockers and majors, one line each.

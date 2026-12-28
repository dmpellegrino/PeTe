# Bohnenblust–Hille inequalities and arithmetic progressions

Daniel M. Pellegrino and Eduardo V. Teixeira · [arXiv:2610.36887](https://arxiv.org/abs/2610.36887)

The formalization covers Theorems A(1–3) and B(1–2), including the optimal restricted constant, the equality and progression obstruction results, the comparison of the two largest coefficients, and counterexamples of arbitrarily large degree with two equal maximal coefficients.

## Principal declarations

| Result | Lean declaration |
| --- | --- |
| Theorem A(1) | [`BHProgressions.PublishedTheorems.theoremA_one`](BHProgressions/ZZZZZZZPublishedTheorems.lean) |
| Theorem A(2) | [`BHProgressions.PublishedTheorems.theoremA_two`](BHProgressions/ZZZZZZZPublishedTheorems.lean) |
| Theorem A(3) | [`BHProgressions.PublishedTheorems.theoremA_three`](BHProgressions/ZZZZZZZPublishedTheorems.lean) |
| Theorem B(1) | [`BHProgressions.PublishedTheorems.theoremB_one`](BHProgressions/ZZZZZZZPublishedTheorems.lean) |
| Theorem B(2) | [`BHProgressions.PublishedTheorems.theoremB_two`](BHProgressions/ZZZZZZZZPublishedBTwo.lean) |

The polynomials are actual complex `MvPolynomial` objects on a finite number of variables. The coefficient norm is the ordinary Bohnenblust–Hille norm, and the supremum is taken over the polydisc. The distinction between equality of norms and equality of their squares is handled explicitly. The construction for B(2) uses the subsequence of degrees sufficient for the existential assertion. The open and closed polydisc norms are identified in `ZZZZZZOpenPolydisc.lean`.

## Verification

On December 28, 2026, all 47 modules were compiled with **Lean 4.19.0** and **Mathlib v4.19.0** (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`), with warnings treated as errors. All 519 named declarations were audited. Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` were reported; none depends on `sorryAx`.

See the [axiom and source-hash audit](audit-lean-4.19.txt). This deposit certifies the formal statements above; it is not a transcription of every sentence of the manuscript.

To reproduce the check, install elan, Git and Python 3, and run from the repository root:

```sh
lake update
lake exe cache get
lake env python3 -u BH-Progressions-Lean/verify.py
```

The script checks the Lean version and source hashes, compiles the 47 modules in dependency order, and verifies all 519 axiom reports. A single module has a default time limit of 180 seconds, adjustable with the environment variable `PA_MODULE_TIMEOUT` (in seconds). Generated proof objects are temporary and not included in this deposit.

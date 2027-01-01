# Bennett's conjecture on absolutely summing inclusions

Daniel M. Pellegrino and Eduardo V. Teixeira

This repository contains the Lean 4 / Mathlib formalization of the endpoint non-summability assertion of Bennett's Conjecture 7.5 (Duke Mathematical Journal 44 (1977), 603–639), over both real and complex scalar fields.

The principal declaration is [`Bennett.bennett_conjecture_7_5`](Bennett/Exponents.lean). The formal statement uses the usual finite-family summing inequality for the inclusion of sequence spaces and the critical exponents `r0` and `s0`. This repository does not claim formal verification of all other results in the manuscript.

## Verification status (2026-12-07)

The preceding revision's Lean audit reported only `propext`, `Classical.choice`, and `Quot.sound` for the principal declaration; no `sorryAx` was reported. That run failed the strict build owing to a linter warning. This snapshot incorporates the linter repair; a successful strict build of the complete corrected snapshot has not yet been confirmed. The source is available for independent verification.

## Reproduce the verification

Install [elan](https://github.com/leanprover/elan), Python 3, and Git. From the repository root, run:

```sh
lake update
lake exe cache get
lake env python3 -u verify.py
```

Lean and Mathlib are pinned to v4.19.0. The script splits the unchanged proof source at complete namespace boundaries, compiles the modules sequentially with warnings treated as errors, and checks the reported axioms. A full check may require substantial time and memory. The generated proof objects are cached under `.lake/`.

The private working repository, unrelated projects and internal development logs are not part of this public deposit.

## Other formalizations

- [Sharp discretization of Lp norms](LpDiscretization-Lean/)
- [Bohnenblust–Hille inequalities and arithmetic progressions](BH-Progressions-Lean/) — Theorems A and B; 47 modules and 519 declarations verified in Lean 4.19.0.
- [Subexponential Bohnenblust–Hille inequalities on finite cyclic groups](CyclicBH-Lean/) — interaction order and total degree, Lean 4.32.0.
- [Typical Bohnenblust–Hille Ratios](Typical-BH-Ratios-Lean/) — Theorems A through F, Lean 4.33.1.

- [Arithmetic and conjugate means](Arithmetic-Means-Lean/) — main results, including the critical exponent and equality cases; 304 declarations verified in Lean 4.32.0.

# Helson–Kulikov–Bayart formal verification

Companion code for [The inequalities of Helson, Kulikov and Bayart for homogeneous polynomials](https://arxiv.org/abs/2612.45837v1), by Daniel M. Pellegrino, Anselmo B. Raposo Jr. and Eduardo V. Teixeira.

The Lean 4.19.0 sources implement the V69 formalization. The recorded audit (`verification.txt`) reports 1,419 theorems depending only on `propext`, `Classical.choice` and `Quot.sound`. The terminal declarations are:

- `Helson.main69` (`Main69.lean`): Theorem A, with uniform positive constants for all positive degrees and 1 ≤ r ≤ 2.
- `Helson.helson69` (`Main69.lean`): Corollary 1.1.
- `Helson.bayart69` (`Bayart69.lean`): Corollary 1.2 for homogeneous polynomials, q = 2.

In manuscript revision V69, Theorem A and Corollaries 1.1 and 1.2 retain the statements listed above. The manuscript and the Lean development are versioned independently. The formal proofs may differ from the proofs in the paper.

The remaining extensions to general even q, total degree, and Dirichlet polynomials are not claimed to be in this formalization.

## Reproduction

With elan installed, run in this directory:

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
```

The source modules and historical verification log are retained unchanged. The Lake configuration includes two additional library declarations (`Symbol62`, `Bound63`) for imported sources. A fresh independent build of this public packaging has not been performed.

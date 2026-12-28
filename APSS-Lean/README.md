# APSS conjectures — Lean formalization

Companion formalization for *The Adamczak–Prochno–Strzelecka–Strzelecki conjectures and a probabilistic Pitt theorem*, by Daniel M. Pellegrino and Eduardo V. Teixeira.

## Scope

The formalization certifies the new estimates for the finite Gaussian matrix norm (Theorem B) and the infinite-matrix boundedness criterion (Theorem C), including endpoints and the passage to actual infinite operators. The already established upper estimate of Latała and Strzelecka, Theorem 2, in the range (1 < p \le 2 \le q < \infty), is supplied as an explicit hypothesis (`LSFiniteCrossingUpper`), rather than re-proved. This is a hypothesis in theorem statements, not a new Lean axiom. Necessity and almost-sure divergence in Theorem C are unconditional. The complete formalization of the other manuscript theorems is not asserted here.

The entry point is `APSSFormalization.lean`. In particular:

- `APSS.theoremB_all_exponents`
- `APSS.theoremC_all_exponents`
- `APSS.theoremC_all_exponents_actual`
- `APSS.theoremC_all_exponents_necessary`
- `APSS.theoremC_all_exponents_failure_probability_one`
- `APSS.APSSActualMatrixBound_norm_iff`

## Reproduction

Install elan, then from this directory run:

```sh
lake update
lake build
lake env lean APSSFormalization.lean
```

The toolchain is Lean 4.32.0 and the external dependencies are pinned in `lakefile.lean`. The published sources are the dependency closure of the entry points. The included `verification.log` records the successful entry-point audit against the previously compiled proof modules on 28 December 2026. It reports only `propext`, `Classical.choice`, and `Quot.sound` for the main theorems; no `sorryAx`. A fresh Lake build of this standalone distribution is not yet recorded.

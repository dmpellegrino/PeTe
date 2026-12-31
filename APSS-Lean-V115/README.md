# APSS/Pitt V115 — checked Lean integration

Public companion overlay of the unmodified PeTe/APSS-Lean baseline at commit `5bbf0d2680b171de330486b1b18ed988cb722078`. Lean 4.32.0; Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`.

This directory contains only the checked APSS/Pitt integration, together with the build script and audit logs.

## Certified scope

- Theorem A: `APSS.theoremA_sharp_finite` proves sharpness of the critical exponent for all real finite exponents 1 < q < p. Uses actual expected operator norms of independent centered bounded sparse variables with unit u-power integral. The companion `APSS.theoremA_sharp_qone` certifies q = 1 for finite p. `APSS.theoremA_sharp_infinity` certifies p = infinity and q > 1 by duality, and `APSS.theoremA_sharp_corner` certifies p = infinity and q = 1. Thus every exponent regime in Theorem A is covered. The upper L^r estimates are jointly audited as `theoremA_finite_complete`, `theoremA_qone`, `theoremA_infinity_upper` (new, using transpose duality), and `theoremA_infinity_one`.
- Theorem D: `APSS.pitt_probabilistic_clm` proves the infinite passage for every 1 ≤ q < p < infinity, including the two norm inequalities, the almost-sure continuous linear operator, its matrix action and identification of its norm. The new `APSS.pitt_classical_compact` proves the classical theorem without assuming compactness, using gliding-hump blocks and Rademacher averaging. `APSS.pitt_probabilistic_compact` joins classical compactness to the full probabilistic norm and matrix-action conclusions. `APSS.theoremD_sharp` proves the optimal exponent for actual finite-rank operators and uniformly bounded independent centered multipliers on a countable product probability space, including all finite 1 ≤ q < p.
- Gaussian counterexample: `APSS.pitt_diag_exists_compact_clm` and `APSS.pitt_diag_gaussian_no_clm` prove existence of the actual compact diagonal operator and almost-sure failure of a continuous linear operator after Gaussian entry multiplication for all 1 ≤ p ≤ q < infinity. The independent diagonal family suffices. `APSS.pitt_gaussian_preserves_bounded_iff` and `APSS.pitt_gaussian_preserves_compact_iff` certify the two exact preservation equivalences for an array of independent standard Gaussians.
- B and C: the original public baseline is unchanged. The previously established upper estimate of Latała and Strzelecka, Theorem 2, in the range 1 < p ≤ 2 ≤ q < infinity is an explicit hypothesis (`LSFiniteCrossingUpper`), not an additional axiom. Necessity and almost-sure divergence in Theorem C are unconditional. The baseline build succeeded (3483 jobs); `APSSFormalization` and the aggregate import were compiled and audited.

All newly integrated proof modules have successful Lean compilations. 81 explicit axiom audits in 32 overlay proof modules report only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry` or `sorryAx` in the checked sources or final audits.

## Reproduce

Obtain the specified pinned baseline, using its Lean toolchain and dependencies. From this overlay directory run:

```sh
bash build-overlay.sh /path/to/PeTe/APSS-Lean
```

The script builds the baseline, compiles the overlay modules in dependency order without editing baseline files, and compiles `APSSV115Verified.lean`, which jointly imports the verified proof modules and B/C. Individual audits and source hashes are in `audit/`, with the final aggregate audit in `audit/integration.log`.


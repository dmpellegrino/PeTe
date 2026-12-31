# Optimal embeddings of finite-dimensional Rosenthal spaces — Lean 4.19

Daniel M. Pellegrino and Eduardo V. Teixeira.

**Latest certificate: [Revised30 (checkpoint 21)](Revised30/README.md).** Theorems A and B and all four corollaries are covered, with the three classical inputs explicitly identified. See the [terminal axiom audit](Revised30/revised29/logs/RosenthalRevised29Audit.log) and reproduction instructions. The public preprint is [arXiv:2612.01974](https://arxiv.org/abs/2612.01974).

## Historical checkpoint

Companion to [arXiv:2612.01974v2](https://arxiv.org/abs/2612.01974v2) (19 pages, revised 29 December 2026). This directory contains the unchanged 286-module weighted-space checkpoint (V48, checkpoint 19), with the following correspondence to the published statements:

| Article v2 | Lean declarations |
| --- | --- |
| Theorem A (arbitrary weights, both scalar fields, both norms, uniform distortion thresholds) | [`RosenthalV48TheoremA`](V48/RosWeightedLargeDistTerminal.lean), [`RosenthalV48TheoremA_minimum`](V48/RosWeightedMinTheoremA.lean) |
| Theorem B (critical distortion and quantitative sharpness, both scalar fields) | [`RosenthalV48_theoremB_real` and `RosenthalV48_theoremB_complex`](V48/RosWeightedEndpointFinal.lean) |
| Corollary 7.1 (real Euclidean section estimates and both sharp examples) | [`RosenthalV48GeomCorollary`](V48/RosWeightedGeomCorollaryFinal.lean) |
| Corollary 7.2 (conditional on the stated classical JMST and FLM conclusions) | [`RosenthalV48SymmetricBasis_corollary`](V48/RosWeightedSymmetricBasisSectionSize.lean) |

The formal statements use zero-based coordinate indices, the least feasible embedding dimension, and the equivalent multiplicative form of the inequality in Theorem B. They do not assert that every lemma or every proof in the PDF has been formalized verbatim.

## Verification and reproduction

The original [verification log](V48/verification-19.log) records successful individual module compilations and incremental builds, including the terminal axiom reports (only `propext`, `Classical.choice`, and `Quot.sound`). The two classical inputs to Corollary 7.2 remain explicit hypotheses. The 286 Lean files, build script, toolchain and historical log are preserved unchanged; on republication, the terminal statement correspondence and dependency order were checked, but no new independent clean compilation is claimed.

Use Lean `v4.19.0` and a built compatible mathlib checkout (v4.19.0), including its package dependencies:

```bash
cd V48
export LEAN_BIN=/absolute/path/to/lean
export MATHLIB_DIR=/absolute/path/to/mathlib4
bash build.sh > local.log 2>&1
tail -n 4 local.log
```

The script compiles all 286 source modules in dependency order and prints `EXIT=0` on success. See [the original checkpoint notes](V48/README.md) for details.

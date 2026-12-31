# Optimal embeddings of finite-dimensional Rosenthal spaces — Revised30
Daniel M. Pellegrino and Eduardo V. Teixeira.

Lean 4.19.0 / Mathlib v4.19.0. Companion to [arXiv:2612.01974](https://arxiv.org/abs/2612.01974) and the revised manuscript prepared on 30 December 2026. This is the source-only publication of checkpoint 21: the 286 original modules are identical to the historical V48 checkpoint, with fifteen additional certified modules (including the terminal audit). The manuscript itself is not republished here.

## Correspondence with Revised30

| Result | Certificate |
| --- | --- |
| Theorem A, both scalar fields and both norms | [RosenthalV48TheoremA_minimum](RosWeightedMinTheoremA.lean) and [RosenthalV48Main](RosWeightedMainV48.lean) |
| Theorem B, universal critical distortion and quantitative dimension estimate | [RosenthalV48Main](RosWeightedMainV48.lean), [real and complex endpoint results](RosWeightedEndpointFinal.lean) |
| Corollary 6.1, logarithmic gap | [RosenthalRevised29Corollary61](revised29/certified/RosWeightedLogGap.lean) |
| Corollary 6.2, independent variables | [RosenthalRevised29_independent_conditional and independent_model_of_norm_comparison](revised29/certified/RosWeightedIndependentCorollary.lean) |
| Corollary 8.1, Euclidean sections and both sharpness assertions | [RosenthalV48GeomCorollary](RosWeightedGeomCorollaryFinal.lean) |
| Corollary 8.2, symmetric bases | [RosenthalV48SymmetricBasis_corollary](RosWeightedSymmetricBasisSectionSize.lean) |

Theorems A and B and Corollaries 6.1 and 8.1 are unconditional. Corollary 6.2 takes the classical Rosenthal two-sided norm comparison as an explicit hypothesis. Corollary 8.2 takes the classical finite-dimensional symmetric-basis classification and Euclidean distortion-reduction conclusions as explicit hypotheses:

- H. P. Rosenthal, Israel J. Math. 8 (1970), 273–303.
- W. B. Johnson, B. Maurey, G. Schechtman and L. Tzafriri, Mem. Amer. Math. Soc. 19 (1979), no. 217.
- T. Figiel, J. Lindenstrauss and V. D. Milman, Acta Math. 139 (1977), 53–94, (2.10).

These are theorem hypotheses, not added global Lean axioms. The formal statements certify the principal results and need not reproduce the manuscript proofs verbatim.

## Verification

Checkpoint 21 records 286 original modules successfully recompiled (zero failures or blocked modules), and 15 certified additions. The terminal [axiom audit](revised29/logs/RosenthalRevised29Audit.log) reports only propext, Classical.choice, and Quot.sound. See the [audit source](revised29/certified/RosenthalRevised29Audit.lean), [complete audit summary](revised29/audit-summary.txt), [baseline replay log](revised29/baseline-replay-snapshot.log), and [baseline source hashes](revised29/baseline.sha256). The source hashes were compared against the already-public V48 source files on publication. The logs are from the checkpoint build, not a new compilation conducted on GitHub.

## Reproduction

Use Lean 4.19.0 and a built matching Mathlib v4.19.0 checkout including its dependencies.

```bash
export LEAN_BIN=/absolute/path/to/lean
export MATHLIB_DIR=/absolute/path/to/mathlib4
bash verify.sh
```

The script checks the original source hashes, rebuilds the baseline and all certified additions, and prints the terminal axiom report. Uncertified experimental files and generated binaries are intentionally excluded.

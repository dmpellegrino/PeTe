# Optimal embeddings of finite-dimensional Rosenthal spaces — Lean formalization

Daniel M. Pellegrino and Eduardo V. Teixeira · Lean 4.19.0

## Latest certificate: manuscript V48 (checkpoint 19, 28 December 2026)

[Open the updated formalization (V48)](V48/README.md).

- Theorem A (arbitrary nonincreasing weights, both scalar fields, sharp dimension bounds and distortion thresholds): [RosWeightedMainV48.lean](V48/RosWeightedMainV48.lean).
- Theorem B (critical distortion and quantitative example, both scalar fields): same terminal module.
- Euclidean-section corollary, including both sharp examples: [RosWeightedGeomCorollaryFinal.lean](V48/RosWeightedGeomCorollaryFinal.lean).
- Symmetric-basis corollary: [RosWeightedSymmetricBasisSectionSize.lean](V48/RosWeightedSymmetricBasisSectionSize.lean), conditional on the explicit classical JMST classification and FLM distortion-reduction conclusions.

The main theorems and geometric corollary are certified without additional axioms; the two classical inputs to the final corollary are not formalized here. The updated project contains 286 Lean modules, a [build script](V48/build.sh) and the [verification log](V48/verification-19.log). The earlier equal-weight certificate remains below and in this directory.

---

## Optimal embeddings of finite-dimensional Rosenthal spaces

Lean 4.19.0 · Theorem A of *Optimal embeddings of finite-dimensional Rosenthal spaces* by Daniel M. Pellegrino and Eduardo V. Teixeira

## What to check

The terminal statement is **RosenthalTheoremA** in **RosCheck.lean**. The last section of verify.log prints the definitions, theorem and axiom report. Its only mathematical parameter is a finite exponent p > 2. Lean uses an extended nonnegative real p with an instance of 1 ≤ p and a proof of 2 < p.toReal. Since infinity has toReal equal to zero, this excludes infinity.

For each such p there are D₀,H ≥ 1 such that for every D ≥ D₀ there is c > 0 for which the least feasible dimension N satisfies

    c min{n^(p/2), n + w^(2p)n^(p−1)} ≤ N ≤ H min{n^(p/2), n + w^(2p)n^(p−1)}

for all positive n, all 0 ≤ w ≤ 1 and both scalar fields, with the same c,H. The second conjunct gives the lower estimate for every feasible target dimension at every D ≥ 1, including D below D₀. If there is no embedding at such a distortion, this agrees with the manuscript's infinity convention.

RosComplex.lp uses the mathlib PiLp norm. RosComplex.ros is the maximum of the p-norm and w times the Euclidean norm. RosMain.Fits asks for a linear map with lower bound a > 0 and upper bound aD. RosMain.injective proves injectivity. RosMain.Optimal uses IsLeast over natural dimensions. The positive lower bound rules out dimension zero.

The result covers Theorem A. It does not certify the subsequent corollary, the full Figiel–Lindenstrauss–Milman theorem or every proof as printed.

## Proof map

* RosChoice.lemma21, RosFamily.lemma22 and RosPartition.lemma23 establish the counting, sparse and general partition estimates. Coordinates are Fin m × Fin b. RosPartition.squared_blocks uses the ceiling in the paper.
* RosComplete.sections proves the Euclidean embedding needed in Lemma 2.4 by a finite random sign argument. See EUCLIDEAN.md.
* RosAssembly and RosPadding assemble and reindex the linear operator. RosRound and RosCost handle rounding, padding and the dimension estimate. RosMiddle, RosSum and RosUpper.powered_sections treat the weight ranges. RosNorm converts p-th powers to norm estimates. RosComplex and RosReverse implement the field transfers.
* RosJS.johnson_schechtman proves the real lower estimate of Johnson and Schechtman, Proposition 2. RosKh proves the Khintchine upper estimate by sign flips and interpolation. RosSigns and RosRows supply the row estimates. RosJSCalc combines them. RosJS.lower incorporates injectivity and the change of field.
* RosFinal.from_sections combines these results using a supplied Euclidean embedding. RosComplete.theoremA supplies it from RosComplete.sections. RosCheck adds the lower bound for arbitrary distortion.

Earlier conditional deductions remain in the source for comparison. In particular RosMain.theoremA and RosFinal.theoremA are intermediate statements. Neither FLM nor JS nor GaussianInput is required as a hypothesis of RosenthalTheoremA. No ConvexGeom installation is required.

## Reproduction

Use leanprover/lean4:v4.19.0 with a built mathlib checkout at c44e0c8ee63ca166450922a373c7409c5d26b00b (v4.19.0) and its dependencies. Extract into a fresh directory and run from that directory using Bash, with the paths adjusted to the local installation.

    export LEAN_BIN=/absolute/path/to/lean
    export MATHLIB_DIR=/absolute/path/to/mathlib4
    bash verify.sh > local.log 2>&1
    tail -n 4 local.log

MATHLIB_DIR must contain .lake/build/lib/lean and .lake/packages. verify.sh compiles each project module in dependency order and stops on the first error. A successful run ends with EXIT=0. The .olean files are generated locally and are not part of the source archive. The last axiom check should list only propext, Classical.choice and Quot.sound. Compare the printed theorem type as well as this list.

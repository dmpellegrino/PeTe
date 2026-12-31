# Rosenthal V48 — Lean 4.19 checkpoint 19

## Both main theorems certified

The terminal module `RosWeightedMainV48.lean` proves
`RosenthalV48Main`, combining Theorem A and Theorem B over both
scalar fields. The terminal statements depend only on the standard
Lean axioms propext, Classical.choice and Quot.sound.

### Theorem A

`RosenthalV48TheoremA` in `RosWeightedLargeDistTerminal.lean`
certifies the complete dimension lower bound, and the uniform upper
bounds for X and Y at the respective distortion thresholds, real and
complex, for arbitrary nonincreasing weights in [0,1].
The lower constant depends only on p; the upper constant depends only
on p and epsilon. The statements bound all feasible dimensions and
provide a feasible dimension satisfying the upper bound.

The previously missing optimal-dimensional frames are now certified
unconditionally: `RosenthalV48_frame_real` and
`RosenthalV48_frame_complex`. The proof uses Rademacher moments,
truncated exponential estimates, finite nets, a finite union bound
and orthogonalization. The large-distortion grouping construction
and the uniform comparison of regimes have also been certified.

### Theorem B

`RosenthalV48_theoremB_real` and `RosenthalV48_theoremB_complex`
in `RosWeightedEndpointFinal.lean` prove the universal critical
distortion 2^(1/p) and the quantitative example, with the same
exponent (p-2)/(p+6) as in the manuscript. The formal statement uses
the attained least feasible natural dimensions and the equivalent
multiplicative inequality. The sequence is cofinal in dimension.

### Consequences and corollaries

The actual minimum embedding dimensions (including infinity if no
embedding exists) are defined and Theorem A is restated for these minima.

The geometric corollary, `RosenthalV48GeomCorollary`, is certified
unconditionally, including both sharp examples for each prescribed
order of the largest distortion-two Euclidean section. In particular,
`sectionDim_lower` independently proves the needed lower section-size
bound using finite Rademacher arrays, Gaussian moment approximation,
concentration and a finite net. The corresponding upper bound and both
embedding-dimension estimates are also certified.

The symmetric-basis corollary is certified in
`RosenthalV48SymmetricBasis_corollary`, conditional only on the explicit
classical JMST classification and FLM distortion-reduction conclusions.
The weighted-model section-size conclusion, previously an additional
hypothesis, is now independently certified. The two remaining classical
inputs are not proved in this checkpoint. No custom axioms or admitted
proofs are present in the checked modules.

## Reproduce

Use Lean 4.19.0 and a compatible built mathlib:
    export LEAN_BIN=/absolute/path/to/lean
    export MATHLIB_DIR=/absolute/path/to/mathlib
    bash build.sh

The log records successful individual module compilations and
axiom checks. The ZIP contains source modules, not .olean files.
Earlier public certificate for the symmetric theorem:
https://github.com/dmpellegrino/PeTe/tree/main/Rosenthal-Lean.
This checkpoint does not modify the public repository.

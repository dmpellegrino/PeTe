# Typical Bohnenblust–Hille Ratios

Run `bash verify.sh` in this directory with elan, Git, Python 3 and network access. This separate project targets Lean 4.33.1.

The local check used Lean directly with the pinned mathlib and geometric inequality sources, compiled in dependency order. `checked.txt` records 365 axiom reports from a single Lean session importing all project modules. The 46 modules of the geometric inequality and the applications to Theorem B were rebuilt after the import changes. The Lake wrapper is provided for reproducing the check on a fresh machine.

## Main declarations

- `Ratios.lean` includes Lemmas 3.1, 3.3, 3.8 and 3.10, the grid identities, radial decomposition, the numerical reductions for Theorem A and the necessity in Theorem B.
- `Applications.lean` applies the complex geometric inequality and proves (4.5). `SlepianCov.lean` gives the covariance version of Slepian. The only remaining hypothesis in `theoremBFromLarge` beyond the support assumptions is the large-support estimate (3.25).
- `Translation.lean` proves `lemma34` on the closed polydisc and `lemma39` on the torus. The latter gives the sharper first bound of (3.32), with the exponential bound following from `Disk.exp_bound`. Theorem B holds without further probabilistic assumptions for eventually bounded roots of the support cardinalities in `theoremBBoundedRoots`.

- `Moments.lean`, `Packing.lean`, `Threshold.lean` and `MeasureBound.lean` prove Lemma 3.5 for homogeneous supports. The moment estimate is for the all-ones coefficients needed here.
- `LargeNumbers.lean` and `Large.lean` prove the reduction from the Gaussian maximum estimate on the selected points to (3.25) and Theorem B. See `largeReduction` and `theoremBFromComparison`.
- `Comparison.lean` and `gridFromLaws` construct the equicorrelated comparison and apply Slepian. 
- `Mills.lean`, `Independent.lean`, `RadialLaw.lean` and `Evaluation.lean` prove the standard normal tail estimates, the independent maximum formula, the Gaussian law of the coefficient vector and the evaluation covariance identity.
- `TheoremB.lean` proves `TypicalBH.theoremB` in both directions for arbitrary sequences of nonempty supports, homogeneous in degree m for m ≥ 2. There are no extra Gaussian comparison or growth hypotheses. The sequence is indexed by natural numbers, with arbitrary nonempty supports at 0 and 1.

- `TheoremA.lean` proves (1.1) with the absolute constant `constantA 600` and (1.2) for the product of the normalized sphere measures. The product uses indices starting at zero, with two irrelevant initial coordinates. `SharpA.lean` proves sharpness on singleton supports.
- `SplitA.lean` and `JoinLaw.lean` split off the two distinguished coordinates and verify the reconstructed Gaussian law by characteristic functions. `SmallEvent.lean`, `FiberA.lean` and `PairA.lean` prove the conditional estimate and integrate it. `CasesA.lean` handles the other support sizes. `ProductA.lean` gives the almost sure implication.

- `Full.lean` constructs the full support and proves its cardinality. In `FullLimits.lean`, `fullZero` proves that convergence to zero in measure for full complex supports is equivalent to dimension at least two eventually.
- `Height.lean`, `RootE.lean` and `FixedRoot.lean` prove (8.2), (8.3) and the fixed-dimension limits. `ScaleC.lean` transfers convergence in measure across changing normalizations. `theoremEFromC` and `fixedFromC` derive (1.8) and (1.6) assuming (1.4) along the given sequence.

- `SupportMoments.lean` proves Lemma 6.1(i) by symmetry and transfer between adjacent indices. `GrowthC.lean` proves the uniform growth estimates of Section 6.5.
- `CoordC.lean` verifies the product law of the complex coefficients. `MomentC.lean`, `TiltC.lean` and `PowerC.lean` give fixed-deviation estimates by dominated convergence and exponential tilting.
- `QuotientC.lean` and `TransferC.lean` transfer the normalized quotient to the sphere. `NumeratorC.lean` proves that for every fixed positive deviation the error probability for U is at most 2r^N for some r in (0,1) and all sufficiently large degrees, uniformly in the support. This suffices for convergence and does not assert the full varying-deviation estimate (6.22). In `normalizedFromSup`, (1.4) is reduced to convergence of the normalized Gaussian supremum V.

- `BoxC.lean` and its dependencies prove Lemma 6.1(ii). The angular box has dimension n−1. The continuous L² map has a pointwise complex-linear representative, with unit second moment, the stated increment estimate and the exact normalized supremum. `MaximumC.lean` proves equality of the polydisc and torus suprema for arbitrary finite supports.
- `FirstGridC.lean` constructs the first grid in Lemma 6.2 and bounds the probability that its maximum exceeds s by exp(H + (n−1) log(10 log m) − s²).
- `ChainSup.lean` controls the continuous supremum using nested scales, a union bound over neighboring grid pairs, and continuity. `UpperC.lean` gives a uniform tail bound at all levels above the grid threshold. This direct chaining proof bypasses the separate concentration estimate (6.5).
- `Lemma62.lean` proves integrability, the uniform expectation bound and the upper large-deviation bound of Lemma 6.2. `OneSideC.lean` proves that for every fixed 0 < y < 1 the probability that the normalized spherical ratio is below y tends to zero.

- `Lemma63.lean` proves (6.7) for every positive error, eventually in m and uniformly over n ≥ (log m)². This proof uses an elementary binomial mode bound, Fourier coefficient extraction from finite geometric sums, dominated convergence, Jensen averaging over the common phase, and a product Haar integral. The exponent k is the ceiling of n/(log m)². This avoids the phase minimization and discretization in the manuscript.
- `SelectC.lean` applies the strengthened packing lemma `greedySharp` to produce at least exp((1−ε)H) points with pairwise absolute normalized covariance at most 1/log m.
- `Lemma64.lean` proves both lower bounds in Lemma 6.4 uniformly for n ≥ (log m)². `sublevel64` also bounds the probability below each fixed fraction of √(NH).
- `Card65.lean` proves exp((1−ε)H) ≤ N in the smaller dimensions from the binomial coefficient bound. `Ball65.lean` applies the shifted grid inequality with zero shift. `Lower65.lean` combines both ranges of dimensions.
- `Proposition65.lean` proves the uniform estimates for the mean, convergence in Gaussian measure and the logarithmic tail rate for every fixed x > 1.
- `UniformCi.lean` proves (1.4) uniformly for n ≥ 2. `RateC.lean` proves (1.5) uniformly for n ≥ 2, including strict positivity of the tail probability for sufficiently large degrees. `RareC.lean` shows that the numerator error is smaller than exp(−AH) for each fixed A.
- `MainCE.lean` proves (1.4) along arbitrary sequences with dimensions eventually at least two, (1.6) in fixed dimension and Theorem E with limit 2√2.

`Lemma72.lean` proves Lemma 7.2 for fixed real dimension n ≥ 2. The proof compares the coefficient norm with the Euclidean norm and uses the variance estimate in `RadiusD.lean`. The real Gaussian used here has coordinate variance 1/2 before multiplication by √2.

`SmallBallD.lean` proves the second bound of Lemma 7.3 with constant 4(n+1) by separating the even and odd exponents of one variable. `UpperRatioD.lean` deduces the Gaussian upper tail estimate of order v⁻² in fixed dimension. `SphereD.lean` transfers the real ratio law to the sphere for every Borel set. `Tail74.lean` proves the upper-tail assertion of Proposition 7.4 with constant 16(n+1) and the exact one-dimensional value.

`CubeTailD.lean` uses Abel summation and reflection at the first crossing to bound the probability that the real supremum exceeds u√N by 4ⁿ/u². `FixedD.lean` proves the lower-tail estimate of Proposition 7.4 with order v² in fixed dimension, (1.7) and the necessity direction of Theorem D. This proof bypasses the uniform expectation estimate of Lemma 7.3, which remains open. `GrowthD.lean` derives sufficiency from (7.22), still pending.

`TheoremD.lean` proves the full equivalence for positive dimensions. `SignPackD.lean` constructs exponentially many separated vertices. `EdgeD.lean` and `SwapD.lean` count unit transfers between exponents to bound the normalized covariance by 4/5. `SeparatedD.lean` applies Slepian comparison to these vertices. The proof uses a vanishing error probability and does not require the exponential rate in (7.22).

`SupportF.lean` and `FormF.lean` identify the multilinear norm with a polynomial supremum on m blocks. `KernelF.lean` proves factorization of the normalized covariance modulus. `NumeratorF.lean` proves (9.27). `GridF.lean` derives (1.10) assuming `packingF` and `upperF`. `PackingF.lean` proves `packingF` using a finite alphabet of phases and a separated code. `UpperF.lean` proves `upperF` by fixing one phase per block, then rounding each remaining phase with a quadratic loss. `TheoremF.lean` combines both bounds. The declaration `equation110` states (1.10) using the multilinear norm directly.

The main statements of Theorems A through F are verified. Some intermediate estimates and ancillary results in the paper are outside this verification.

## External proofs

- [Geometric Brascamp–Lieb](https://github.com/hanyi162013-Yihan/geometric-brascamp-lieb/tree/9155169a5ba8f7db77c01c446430e50c0daceb7d), Apache 2.0. The library's Lean 4.33.0 sources compile against the Lean 4.33.1 mathlib revision specified here.
- [Slepian comparison by tc](https://prove2.me/submissions/9d3a4a1a-f27d-4f32-9255-5cf5c1b6bb88), from [Formalpedia](https://github.com/prove2me/formalpedia/tree/919d330fa98a790175cff0dde487f3b2602b875f), Apache 2.0. The preparation script checks the source blob, replaces the broad definition import with the mathlib modules used by the proof and appends an axiom check. The theorem is exported as `solution`.

# Subexponential Bohnenblust–Hille inequalities on finite cyclic groups

The original V07 Lean source proves the dimension-free subexponential estimate answering the question studied by Daniel M. Pellegrino and Anselmo Raposo Junior. This variant uses fourth moments, balanced partitions and a circle argument. It does not establish the sharper leading constant in Theorem A or address the Bohr radius.

## Reproduction

With elan and Git installed, run in this directory

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true CyclicBH_V07.lean

The local verification used Lean 4.32.0 and a preinstalled Mathlib with the matching toolchain. The Lake file selects the corresponding release for a fresh installation. The local test used the standalone source with only Mathlib and its dependencies available. See verification.txt for the output and source checksum.

## Statements

* CyclicBH.cyclicInteraction bounds the coefficient norm for every positive d and every dimension n. The support counts the nonzero entries of the frequency.
* CyclicBH.cyclicTotalDegree uses the sum of representatives in {0,...,q-1}.
* CyclicBH.boundRoot with k=q gives convergence of the d-th root of the explicit bound to 1.

The group is represented additively by ZMod q. The character at frequency k is exp(2πi kx/q). The transform uses the conjugate character and uniform probability. The function norm is the supremum norm.

## V08 checkpoint (2026-12-31)

V08 is additive: `CyclicBH_V07.lean` and its original `verification.txt`
are unchanged. The new entry point is `CyclicBH_V08.lean`.

* **ConstantExtension** and **IntegrationExtension**: replace the V07
  numerical exponent coefficient 100 + 30 log(q+2) by 42 + 12 log(q+2),
  for all positive degrees, including the Fourier interaction and total
  degree bounds. The improved bound is strictly smaller and bounds the
  optimal uniform constant.
* **AsymptoticExtension**, **OptimalAsymptoticExtension**, and
  **OptimalAttainmentExtension**: prove uniform geometric envelopes for
  every base 1+epsilon > 1; define the least nonnegative admissible BH
  constant over all finite dimensions, prove its admissibility, and
  prove convergence of its d-th root to 1.
* **BohrExtension** and **BohrCounting**: prove weighted Fourier majorants,
  exact support generating functions and explicit sufficient radial
  inequalities for mean-zero functions of interaction order at most d.
  For d >= 2 and s = 2d/(d-1), a sufficient condition at radius r >= 0 is
  B(q,q,d) * ((1+(q-1)r^s)^n-1)^(1/s) <= 1.

V08 certifies 25 additional named lemmas/theorems. All 117 named
lemmas/theorems of V07 and the extensions were audited together
(`AuditV08.lean`); only the standard Lean axioms propext, Classical.choice
and Quot.sound occur. Neither the sharper leading constant of the
article's Theorem A nor its full Bohr-radius result is claimed to be
formalized in this checkpoint. The original mathematical manuscript is
not modified.

### Reproduction of V08

    lake update
    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true AuditV08.lean

Local verification was performed using the Lean 4.32.0 executable directly
with precompiled Mathlib and its dependencies on LEAN_PATH. Every source
module was compiled with `-DwarningAsError=true` and the resulting modules
were used for the joint audit. The full audit output and checksums are
included in `verification_V08.txt`.

## V09 checkpoint (2026-12-31)

This checkpoint follows the statements in arXiv:2608.05366v2, particularly
Sections 4–6. All V07 and V08 source files and their audit records remain
unchanged. The new entry point is `CyclicBH_V09.lean`.

* **LayerCounting**, **HomogeneousBohr**, **SidonRadius**, and
  **SidonEquivalence**: exact layer cardinality, optimal BH–Hölder lower
  estimate (including degree one), the actual supremum definition of the
  homogeneous Bohr radius and its identity with the inverse d-th root of
  the Sidon constant (6.1–6.3).
* **RandomSigns**, **FourierSynthesis**, and **LayerRandomSigns**: finite
  exponential-moment proof of Lemma 6.1 and the random-sign upper estimate
  for the exact interaction Bohr radius. Together with the lower estimate,
  this gives the two finite inequalities (6.5).
* **SharpConstantV09** and **SharpLimitV09**: certify the numerical bounds
  in Lemma 4.7 needed for the upper estimate, the eventual admissibility
  of the rounded split, the coarse exponential bound for the optimal BH
  constants, and the precise constants c_2 and c_q. Theorem A's sharp
  asymptotic bound follows in Lean **conditional on the exact recurrence
  of Proposition 4.3**, which is an explicit hypothesis, not an axiom.
  The sharp recurrence itself, and the joint asymptotics (6.7) and
  Corollary 6.3, are not yet certified.

Reproduction: use the same Lean version as V08, run `lake build`, and
then `lake env lean -DwarningAsError=true AuditV09.lean`. Local verification
uses direct Lean invocations with the Mathlib dependencies on LEAN_PATH.
The V09 audit and source checksums are in `verification_V09.txt`.

## V10 checkpoint (2026-12-31)

V10 is additive to V07–V09. Its new entry point is `CyclicBH_V10.lean`.
It adds 59 public named theorems and lemmas (215 audited in total).

* **BohrBinomialV10**, **BohrAsymptoticV10**, and **BohrRegimesV10**:
  prove the joint binomial asymptotic (6.9) by an elementary finite
  estimate; formalize the joint radius asymptotic (6.7) and both regimes
  of Corollary 6.3 including (6.10), without additional hypotheses.
  Combined with V09, the statements in Section 6 are certified.
* **RecurrenceV10**: exact Bernstein coefficient estimate
  (Lemma 3.5) and exact mixed-polarization estimate (Lemma 3.6) in the
  unnormalized binomial coefficient convention used by the V07
  `polar` construction. The loss is exactly choose(2*d,2*m).
* **OrbitV10**: actual permutation orbit cardinalities for tuples in
  which only the dummy symbol may repeat, exact factorial ratio,
  and mixed-coefficient bound (3.37) for concatenated blocks satisfying
  this condition.
* **PottsV10**: positive normalized product kernel, exact Fourier
  multiplier (3.3), Parseval and noise-energy estimate, real-to-complex
  domination, conversion from complete-graph log-Sobolev parameter to
  gamma, and exact Corollaries 3.2–3.3 / block-row estimate (4.6–4.8)
  conditional on the sharp real hypercontractivity input stated as
  `RealPottsHC`. No assertion of the classical sharp log-Sobolev
  theorem or Gross's implication is introduced as an axiom.
* **BleiOverlapV10**: weighted Hölder allowing zero weights/marginals
  and interpolation for overlapping projections conditional on the
  generalized fiber-product (Finner) inequality.

The main remaining work for the sharper assertion of Theorem A is the
full overlapping-cover inequality, the sharp real hypercontractive
input and the integration of all exact ingredients into Proposition
4.3. The sharp recurrence remains an explicit hypothesis of the V09
asymptotic reduction, not an artificially introduced axiom.

Reproduction: with the existing Lean/Mathlib toolchain, run
`lake build` and then `lake env lean -DwarningAsError=true AuditV10.lean`.
Local verification compiled each new module directly with the existing
Mathlib cache and ran the joint audit. See `verification_V10.txt` for
the complete audit and source checksums.

## V11 checkpoint (2026-12-31)

V11 extends V10 without modifying any earlier proof modules. It adds 67
public named theorem/lemma declarations, all compiled and audited (282
in the joint audit). The entry point is `CyclicBH_V11.lean`.

* **BleiFinnerV11**: full normalized and unnormalized Finner inequality
  by coordinate induction, the uniform subset covering identity, and
  the geometric-mean and powered forms of the overlapping Blei
  inequality (Lemma 3.4), without hypotheses beyond the finite setup.
* **HypercontractiveV11**: general finite-kernel tensorization, with the
  exact probability normalization; the single-site estimate implies
  real Potts hypercontractivity in every finite dimension.
* **BinaryPottsV11**: the sharp real binary hypercontractive inequality
  for all 1 < p <= 2, including the scalar calculus proof.
* **SharpRecurrenceV11**: canonical sorted padded supports, injective
  row/column compression and the exact recurrence of Proposition 4.3
  throughout 2 <= m <= d, conditional *only* on sharp real Potts HC.
  The full overlapping Blei and exact mixed polarization are proved.
  Theorem A is derived under that classical input alone.
* **DegreeOneV11**: Lemma 4.4, with the stronger elementary bound
  1 + 4(q-1) in place of 1 + 2 pi(q-1).
* **EndpointV11**, **BinaryEndpointV11**: exact endpoint interpolation
  and coarse recurrence of Lemma 4.5 and Proposition 4.6, conditional
  on real HC at p=3/2 in general and unconditional for q=2.
* **BinaryTheoremAV11**: Theorem A including the leading constant 2
  and announced remainder is fully certified for q=2.
* **PottsVarianceV11**, **SharpConsequencesV11**: the remaining sharp
  HC input for general q is equivalently a scalar inequality over q
  nonnegative values, namely mean(g)^2 + rho^2 Var(g) <=
  mean(g^p)^(2/p), at rho=(p-1)^gamma_q. Theorem A is proved conditional
  on exactly this one-site inequality at the BH exponents. The
  total-degree consequence uses the actual optimal uniform constant.

For q >= 3 the sharp one-site inequality is NOT claimed to be
formalized. The paper-specific recurrence, asymptotic calculation,
and tensorization no longer contain unresolved steps. Section 6 and
the non-sharp dimension-free subexponential result for arbitrary q
remain unconditional from earlier checkpoints.

Verification: direct compilation of all V11 modules and the entry
point using the existing Lean 4.32.0/Mathlib cache with
`-DwarningAsError=true`; the joint `AuditV11.lean` reports only
propext, Classical.choice, Quot.sound or no axioms. No sorry or
artificial axioms are used. See `verification_V11.txt`.
A reproducible Lake target is also provided; a fresh Lake build was
not executed in this environment.

## V12 checkpoint (2026-12-31): main results completed

The missing sharp one-site HC input of V11 is now proved in Lean.
V12 contains an unconditional proof of **Theorem A for every q >= 2**
with the exact published leading coefficient and logarithmic remainder,
and the dimension-free total-degree conclusion of Corollary 1.1.
It adds 46 public named theorem/lemma declarations (328 total audited).
All preceding proof modules and their verification records are preserved.

* **BernoulliConstantV12**, **BernoulliLSV12**: the two-point
  log-Sobolev inequality with its sharp coefficient, including asymmetric
  weights, zero entries by continuity, and the equal-weight limit.
  The coefficient is bounded by 4 gamma_q for an empirical nontrivial
  split of a uniform q-point law.
* **LSReductionV12**, **LSGroupingV12**, **LSScalingV12**: compact sphere
  maximization, Lagrange multipliers, reduction to at most two values by
  strict convexity, exact empirical Bernoulli entropy and variance,
  followed by homogeneous rescaling to general real vectors.
* **GrossChainV12**, **GrossV12**, **GrossNoiseRangeV12**: the scalar
  Dirichlet form chain inequality and Gross differentiation argument for
  the one-site noise semigroup with the varying exponent, extension by
  continuity to nonnegative functions that may vanish, and tensorization
  to all dimensions and the whole permissible noise interval.
* **SharpLSV12**: integrates the above results to certify the sharp
  complete-graph inequality `uniformLSI_sharp`, the full real Potts
  estimate `sharpRealPottsHC`, exact Proposition 4.3
  `optimalUniformBH_sharpRecurrence`, and `cyclicBH_TheoremA`.
  None of these has an auxiliary log-Sobolev or hypercontractivity
  hypothesis.
* **FinalConsequencesV12**: complex hypercontractivity, Corollary 3.2,
  Proposition 4.6 and the total-degree consequence
  `cyclicBH_Corollary_1_1`, without external analytic assumptions.

Together with the unconditional Section 6 results in V09–V10, the
principal mathematical statements of the article are now certified.
The formalization is not a line-by-line reproduction of the manuscript:
for example, the analytic input cited in Appendix A has been proved
directly, and some intermediate estimates use alternate finite proofs.

All V12 modules and the aggregator `CyclicBH_V12.lean` compiled directly
with Lean 4.32.0, the existing Mathlib cache, and
`-DwarningAsError=true`. Joint `AuditV12.lean` reports only propext,
Classical.choice, Quot.sound, or no axioms. The proof of Theorem A has
no sorry or artificial axiom. The full audit and checksums are in
`verification_V12.txt`. A fresh Lake build was not executed locally;
the Lake entry point is updated to V12.

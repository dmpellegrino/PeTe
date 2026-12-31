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

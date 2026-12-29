# Subexponential Bohnenblust–Hille inequalities on finite cyclic groups

The single Lean source proves the dimension-free subexponential estimate answering the question studied by Daniel M. Pellegrino and Anselmo Raposo Junior. This variant uses fourth moments, balanced partitions and a circle argument. It does not establish the sharper leading constant in Theorem A or address the Bohr radius.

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

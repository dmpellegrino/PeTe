# Arithmetic and conjugate means

Daniel Núñez-Alarcón and Daniel M. Pellegrino. [arXiv:2612.17777](https://arxiv.org/abs/2612.17777).

The main theorem is `ArithmeticMeans.theoremA` in `ArithmeticMeans.lean`.
The file uses zero-based indexing. Tail x y means y is the conjugate mean of x, and C x is the arithmetic mean. The predicate Attains uses a nonzero nonnegative x and equality of the two norms with the sharp factor. bestConstant_spec gives leastness in the equivalent p-th power formulation.

## Verification
Lean 4.32.0 and the Mathlib commit in lakefile.toml. With the pinned toolchain run lake update, lake exe cache get, then lake build. Run `lake env lean ArithmeticMeans.lean` and `lake env lean Mesh.lean` for the axiom audit. The included axioms.txt records direct Lean verification against that Mathlib checkout. All 313 theorem audits use only propext, Classical.choice and Quot.sound.

## Proof guide

### Finite approximation (Section 6, manuscript V52)

- Lemma 6.1 and Theorem 6.2 use formula13, finite_attainment13 and approximation11 in ArithmeticMeans.lean.
- Corollary 6.3 is certifiedApproximation51 in Mesh.lean. The suffix 51 tracks the draft that motivated this module. nodesFinite51 verifies finiteness of the admissible grid, normalizedMax51 normalizes a maximizer, mesh51 proves the one-sided rounding estimate, and step51, zetaTail51 and truncate51 bound truncation of the output after L entries. gridMax51 proves existence of the finite maximum and bounds the two errors. The final theorem combines these estimates with approximation11. It concerns exact real arithmetic. Floating-point rounding and the decimal enclosure of the critical exponent are outside this audit.
- Proposition 6.4 follows from the finite-support perturbation results below.

### Transition and attainment
- theoremA_first and unique_phase_boundary establish the transition.
- station12, adjacent12 and splice12 supply the maximizing controls and admissibility. prefix_limit12 and bellman_eq_V12 identify the Bellman value under the level condition verified at critical.
- bellman_critical12 supplies the premise of critical_strict11. critical_original12 and subcritical_original exclude equality at and below the transition.
- attainment_original10 proves existence above the transition. compact_extremizers11 gives strong subsequential convergence on the cone.
- normP_eq12 and attainment_iff12 combine these statements in the original norm formulation.
- approximation11 proves the finite error bound using the least finite-support bound.

- formula13 and mass13 give the numerator and denominator for finite support. finite_attainment13, restricted_mono13 and restricted_limit13 give attainment, monotonicity and convergence for the finite best constants in p-th powers.
- improve13 constructs a block perturbation. quotient_gain13 proves strict improvement of the norm quotient with finite support. restricted_one13, restricted_strict13 and strict_zeta13 prove the comparison with the zeta series.

## Scalar recurrence and asymptotic equivalent

For the manuscript coefficients d_{n,N} and e_{n,N}, set i = n-1 and m = N-n. Evaluate rec14 p a m i with a = barrierC p and a = barrierB p, respectively. In particular the first coefficient uses m = N-1, so m+2 = N+1 in the error bounds.

- Theorem 4.1. D14 is the first Bellman value. rec14_brackets, rec14_mono, rec14_error, uniform14 and D_error14 verify the finite approximations. D_cont14, D_mono14, D_eq14 and root_formula14 give continuity, monotonicity, identification with V and the unique root. stationary_root14 and R_formula14 give the maximizing argument and the scalar equation.
- Corollary 4.6. finite_root14 proves existence. finite_root_error14 bounds the error for every such solution. gamma_pos14 and level_slope14 give the explicit constant.
- Proposition 5.2. critical_asymptotic14 gives a maximizing trajectory with a positive finite limit of (i+1)^(1/p) y_i. The construction uses control14 and asym14. The nonattainment statement is proved independently in critical_original12.

The coverage guide refers to mathematical statements. The Lean proofs sometimes follow a different route from the manuscript. The bibliography and historical claims are outside the scope of the formalization.

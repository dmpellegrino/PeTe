# Three problems of Farmer and Johnson on Lipschitz summability

Daniel M. Pellegrino and Eduardo V. Teixeira · [arXiv:2611.36010](https://arxiv.org/abs/2611.36010)

## Scope

All names below are in the FarmerJohnson namespace.

* Problem 2. `IntegralBlock.published_nonintegral` proves the compact countable counterexample in c₀ with a separable reflexive cotype-two target, including nonextension to the bidual and failure of Lipschitz integrality.
* Problem 4. `DR.exists_smooth_realL1_all_failure` gives a smooth contraction from ℓ₁ into any infinite-dimensional real Banach space with relatively compact range and infinite Lipschitz p-summing norm for every finite p ≥ 1. See also `LinearRecovery.linear_recovery_full`.
* Problem 5. `K33.identity_norm` gives the exact norm 3^(1/p) for the six-point graph. `K33.exists_uniform_gap` gives the strict uniform bound for uniformly convex test spaces in the weighted finite formulation.
* `CK.finite_sup_exact`, `CK.ck_testing_exact` and `CK.ck_smooth_failure` cover global testing and the smooth counterexample on C(K).

The specific application to ℓ_{p′} requires a separate formal proof of uniform convexity. The Hilbert Gamma formula and quantitative growth theorem for Hamming cubes are outside the scope of this release.

## Verification

Use Lean 4.19.0 and Mathlib at commit c44e0c8ee63ca166450922a373c7409c5d26b00b. From a built checkout of that Mathlib revision, run

```sh
lake env python3 /absolute/path/to/PeTe/Farmer-Johnson-Lean/verify.py
```

The script checks source hashes, builds the 301 modules in dependency order in a temporary directory with warnings treated as errors, and checks the axiom reports for 1,523 distinct declarations against the allowed set (propext, Classical.choice, Quot.sound). See [the recorded audit](audit-lean-4.19.txt).

# Sharp discretization of Lp norms

[Theorem A](LPChunks/TheoremA.lean) gives a discretization of power moments with prescribed linear costs over the real and complex fields. A single constant works over both fields. The declaration is `PTIterationScale.theorem_A`. It uses [Proposition 2.1](LPChunks/Proposition21Closure.lean).

For $p>2$, $\sigma>0$ and $0<\eta<1$, the nonnegative weights preserve all $s$ costs exactly and approximate the power moments within relative error $\eta$. Their support has cardinality at most

$$C_{p,\sigma}\eta^{-2-\sigma}n^{p/2}+128(s+1).$$

## Verification

Use Lean and Mathlib v4.19.0. Run these commands from the repository root with elan and Git installed.

```sh
lake update
lake exe cache get
lake env bash LpDiscretization-Lean/verify.sh
```

The script builds the 131 modules in [dependency order](modules.txt) in a temporary directory. The final check uses trust level zero. The local Lean check reported

```text
'PTIterationScale.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This directory covers Theorem A. The subsequent corollaries are outside the scope of this verification.

# Euclidean blocks from random signs

This note describes the proof checked in RosComplete.sections. The manuscript derives its Lemma 2.4 from the quantitative Euclidean section theorem. Here the same embedding estimate is proved directly for real ℓp.

Fix p > 2 and a Euclidean unit vector x in dimension b. Write S for the scalar product of x with a uniform sign vector. All expectations below are normalized finite sums.

## One row

Flipping a single sign gives E S² = 1. The moment recurrence of RosKh.step gives E S⁴ ≤ 6 and, more generally,

    E S^(2k+2) ≤ 2(2k+1) E S^(2k).

By the exponential series, E exp(S²/8) ≤ 2. The elementary bound exp(−u) ≤ 1 − u + u² for u ≥ 0 then gives

    E exp((1/2 − S²)/48) ≤ exp(−1/192).

For the upper estimate put t = b^(1−p/2)/16. Since S² ≤ b, one has t|S|^p ≤ S²/16. Using exp(u) ≤ 1 + u exp(u) for u ≥ 0 gives

    exp(t|S|^p) ≤ 1 + t (|S|^(2p) + exp(S²/8)).

By the Khintchine estimate in RosKh.real, E exp(t|S|^p) ≤ exp(Ct) for some C ≥ 1 depending only on p. The details are in RosLow and RosMGF.

## Many rows

Let T have N independent uniform sign rows. For a fixed unit vector the probability that either of the following bounds fails is at most 2 exp(−N b^(1−p/2)/192).

    ∑ⱼ (Tx)ⱼ² ≥ N/2,
    ∑ⱼ |(Tx)ⱼ|^p ≤ N(C+1).

Indeed, multiply the centered exponential bounds over the rows and apply the union bound. RosRandom proves the finite product and selection statements. The first inequality implies the lower p-moment bound by convexity. Put H = 2^(p/2)(C+1). The resulting inequalities are

    1 ≤ (2^(p/2)/N) ∑ⱼ |(Tx)ⱼ|^p ≤ H.

## Uniform control

Set δ = 1/(8 H^(1/p)). RosNet gives a δ-net of the unit sphere of cardinality at most A^b, with A depending only on δ, by comparing volumes of disjoint balls. For

    N = ⌈192(2A+1)b^(p/2)⌉,

the sum of the failure probabilities over this net is strictly less than one. RosBudget and RosMatrix select a single sign matrix that satisfies both bounds on the net. RosExtend normalizes the operator and extends the bounds to the whole sphere by the triangle inequality and the covering property. After rescaling, the lower norm bound is 1 and the upper bound is 4 H^(1/p). Both this bound and N/b^(p/2) are controlled solely by p.

The argument gives the required dimension order. The constants are not optimized.

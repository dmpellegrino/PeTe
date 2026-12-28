import FarmerJohnson.SamplingComparison

/-! A genuine metric space of sampled tuples. Wrapping the tuples
avoids accidentally using Mathlib's sup metric on finite products. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling

noncomputable section

structure SampleTuple (W : Type*) (m : ℕ) where
  val : Fin m → W

def sampleTupleEquiv (W : Type*) (m : ℕ) : SampleTuple W m ≃ (Fin m → W) where
  toFun := SampleTuple.val
  invFun := SampleTuple.mk
  left_inv := by intro u; cases u; rfl
  right_inv := by intro u; rfl

variable {W : Type*} {m : ℕ}

instance [Fintype W] : Fintype (SampleTuple W m) :=
  Fintype.ofEquiv (Fin m → W) (sampleTupleEquiv W m).symm

instance [PseudoMetricSpace W] [NeZero m] : PseudoMetricSpace (SampleTuple W m) where
  dist u v := averagedDist dist u.val v.val
  dist_self u := by simp [averagedDist]
  dist_comm u v := by simp_rw [averagedDist, dist_comm (u.val _)]
  dist_triangle u v z := by
    unfold averagedDist
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _

theorem sampleTuple_dist [PseudoMetricSpace W] [NeZero m] (u v : SampleTuple W m) :
    dist u v = averagedDist dist u.val v.val := rfl

theorem sampleTuple_metric_eq_zero [MetricSpace W] [NeZero m] (u v : SampleTuple W m)
    (h : dist u v = 0) : u = v := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne m)
  have h0 : (∑ i : Fin m, dist (u.val i) (v.val i)) = 0 :=
    (div_eq_zero_iff.mp (show (∑ i : Fin m, dist (u.val i) (v.val i))/(m:ℝ) = 0 from h)).resolve_right hm
  apply (sampleTupleEquiv W m).injective
  funext i
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  rw [← h0]
  exact Finset.single_le_sum (f := fun i => dist (u.val i) (v.val i))
    (fun j _ => dist_nonneg) (Finset.mem_univ i)

/-- Genuine Lipschitz tests on the sample metric are precisely the
functions satisfying the averaged-sum difference bound. -/
theorem sampleTuple_scalar_contraction [PseudoMetricSpace W] [NeZero m]
    (g : SampleTuple W m → ℝ) (hg : LipschitzWith 1 g) :
    ∀ u v : Fin m → W, |g (SampleTuple.mk u)-g (SampleTuple.mk v)| ≤
      averagedDist dist u v := by
  intro u v
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, sampleTuple_dist] using
    hg.dist_le_mul (SampleTuple.mk u) (SampleTuple.mk v)

/-- Sampling averages of a Banach-valued map, an actual finite vector
sum in the given real normed space. -/
def averageMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : W → Y) (u : SampleTuple W m) : Y :=
  (m:ℝ)⁻¹ • ∑ i, b (u.val i)

/-- If a sample lies in the product support, averaging the constant
fiber values gives exactly the original target. -/
theorem averageMap_eq_on_support {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NeZero m] (b : W → Y) (μ : W → ℝ) (y : Y)
    (h : ∀ w, μ w ≠ 0 → b w = y) (u : Fin m → W)
    (hu : tupleMass μ u ≠ 0) : averageMap b (SampleTuple.mk u) = y := by
  have hμ (i : Fin m) : μ (u i) ≠ 0 := by
    intro hzero
    apply hu
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  unfold averageMap
  have hsum : (∑ i : Fin m, b (u i)) = ∑ _i : Fin m, y :=
    Finset.sum_congr rfl fun i _ => h _ (hμ i)
  change (m:ℝ)⁻¹ • (∑ i : Fin m, b (u i)) = y
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast (NeZero.ne m)), one_smul]

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.sampleTuple_dist
#print axioms FarmerJohnson.Sampling.sampleTuple_metric_eq_zero
#print axioms FarmerJohnson.Sampling.sampleTuple_scalar_contraction
#print axioms FarmerJohnson.Sampling.averageMap_eq_on_support

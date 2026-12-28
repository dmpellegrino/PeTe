import FarmerJohnson.ParitySamplingMass
import FarmerJohnson.SamplingSupport

/-! The support union of parity-fiber product measures, with its actual
averaged-sum metric, label contraction, and concatenated ℓ₁ realization. -/
open scoped BigOperators
namespace FarmerJohnson.ParityFibers
open Sampling
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] [MetricSpace V]
variable (o : V) (m : ℕ)

def sampleSupport : Set (SampleTuple (WeightedCube V) m) :=
  {t | ∃ x : V, ∀ i, inFiber o x (t.val i)}

omit [MetricSpace V] in
theorem tupleMass_inFiber (x : V) (t : Fin m → WeightedCube V)
    (ht : tupleMass (fiberMass o x) t ≠ 0) : ∀ i, inFiber o x (t i) := by
  intro i
  apply (fiberMass_ne_zero_iff o x (t i)).mp
  intro h
  exact ht (Finset.prod_eq_zero (Finset.mem_univ i) h)

omit [MetricSpace V] in
theorem tupleMass_mem_support (x : V) (t : Fin m → WeightedCube V)
    (ht : tupleMass (fiberMass o x) t ≠ 0) : SampleTuple.mk t ∈ sampleSupport o m :=
  ⟨x, tupleMass_inFiber o m x t ht⟩

def sampleSupportPoint : sampleSupport o m :=
  ⟨⟨fun _ => ⟨(zeroFiber o).val⟩⟩, o, fun _ => (zeroFiber o).property⟩

variable [NeZero m]

/-- The same distance bound survives averaging the entire tuple. -/
theorem sample_label_distance_le (x y : V) (u v : SampleTuple (WeightedCube V) m)
    (hu : ∀ i, inFiber o x (u.val i)) (hv : ∀ i, inFiber o y (v.val i)) :
    dist x y ≤ dist u v := by
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [sampleTuple_dist, averagedDist, le_div_iff₀ hm]
  calc
    dist x y * (m:ℝ) = ∑ _ : Fin m, dist x y := by simp [mul_comm]
    _ ≤ ∑ i, dist (u.val i) (v.val i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [weightedCube_dist]
      exact fiber_separation o x y ⟨(u.val i).val,hu i⟩ ⟨(v.val i).val,hv i⟩

def sampleLabel (t : sampleSupport o m) : V := Classical.choose t.property

omit [MetricSpace V] [NeZero m] in
theorem sampleLabel_mem (t : sampleSupport o m) :
    ∀ i, inFiber o (sampleLabel o m t) (t.val.val i) :=
  Classical.choose_spec t.property

theorem sampleLabel_eq (t : sampleSupport o m) (x : V)
    (ht : ∀ i, inFiber o x (t.val.val i)) : sampleLabel o m t = x := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  simpa using sample_label_distance_le o m (sampleLabel o m t) x t.val t.val
    (sampleLabel_mem o m t) ht

theorem sampleLabel_lipschitz : LipschitzWith 1 (sampleLabel o m) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq] using
    sample_label_distance_le o m _ _ u.val v.val (sampleLabel_mem o m u) (sampleLabel_mem o m v)

def ambientLabel (t : SampleTuple (WeightedCube V) m) : V := by
  classical
  exact if h : t ∈ sampleSupport o m then sampleLabel o m ⟨t,h⟩ else o

omit [MetricSpace V] [NeZero m] in
theorem ambientLabel_eq (t : sampleSupport o m) : ambientLabel o m t.val = sampleLabel o m t := by
  classical
  simp [ambientLabel,t.property]

theorem ambientLabel_eq_on_support (x : V) (t : Fin m → WeightedCube V)
    (ht : tupleMass (fiberMass o x) t ≠ 0) : ambientLabel o m ⟨t⟩ = x := by
  rw [ambientLabel_eq o m (⟨⟨t⟩,tupleMass_mem_support o m x t ht⟩ : sampleSupport o m)]
  exact sampleLabel_eq o m ⟨⟨t⟩,tupleMass_mem_support o m x t ht⟩ x
    (tupleMass_inFiber o m x t ht)

/-- Concatenation of the weighted-edge coordinate vectors, divided by
the sample size, into a finite-dimensional ℓ₁ space. -/
def sampleEmbedding (t : SampleTuple (WeightedCube V) m) :
    PiLp 1 (fun _ : Fin m × Edge V => ℝ) :=
  (WithLp.equiv 1 _).symm (fun ie => ((m:ℝ)⁻¹) * (l1Embedding (t.val ie.1).val) ie.2)

theorem sampleEmbedding_dist (u v : SampleTuple (WeightedCube V) m) :
    dist (sampleEmbedding m u) (sampleEmbedding m v) = dist u v := by
  rw [PiLp.dist_eq_of_L1, Fintype.sum_prod_type, sampleTuple_dist, averagedDist]
  have hm : (0:ℝ) ≤ (m:ℝ)⁻¹ := by positivity
  change (∑ i : Fin m, ∑ e : Edge V, dist ((m:ℝ)⁻¹ * l1Embedding (u.val i).val e) ((m:ℝ)⁻¹ * l1Embedding (v.val i).val e)) = _
  simp only [Real.dist_eq]
  simp_rw [← mul_sub, abs_mul, abs_of_nonneg hm, ← Finset.mul_sum]
  have h (i : Fin m) : ∑ e : Edge V, |l1Embedding (u.val i).val e - l1Embedding (v.val i).val e| =
      dist (u.val i) (v.val i) := by
    rw [weightedCube_dist, ← l1Embedding_dist, PiLp.dist_eq_of_L1]
    simp only [Real.dist_eq]
  simp_rw [h]
  rw [div_eq_mul_inv, mul_comm]

theorem sampleEmbedding_isometry : Isometry (sampleEmbedding (V := V) m) :=
  isometry_iff_dist_eq.mpr (sampleEmbedding_dist m)

end
end FarmerJohnson.ParityFibers

#print axioms FarmerJohnson.ParityFibers.tupleMass_inFiber
#print axioms FarmerJohnson.ParityFibers.tupleMass_mem_support
#print axioms FarmerJohnson.ParityFibers.sample_label_distance_le
#print axioms FarmerJohnson.ParityFibers.sampleLabel_eq
#print axioms FarmerJohnson.ParityFibers.sampleLabel_lipschitz
#print axioms FarmerJohnson.ParityFibers.ambientLabel_eq
#print axioms FarmerJohnson.ParityFibers.ambientLabel_eq_on_support
#print axioms FarmerJohnson.ParityFibers.sampleEmbedding_dist
#print axioms FarmerJohnson.ParityFibers.sampleEmbedding_isometry

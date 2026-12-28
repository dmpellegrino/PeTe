import FarmerJohnson.ParitySampleGeometry

/-! Recovery of the exact finite-label summing inequality from the
finite ℓ₁ tests constructed by the parity fibers. -/
open scoped BigOperators
namespace FarmerJohnson.ParityFibers
open Sampling
noncomputable section
universe u
variable {V : Type u} [Fintype V] [LinearOrder V] [MetricSpace V]
variable {Y : Type*} [PseudoMetricSpace Y]

/-- All labels are recovered from uniform parity-fiber product tests,
using the exact scalar supremum and a vanishing error. -/
theorem parity_label_admissible (o : V) (T : V → Y) (p C : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ (m : ℕ) [NeZero m], Summing.Admissible (T ∘ sampleLabel o m) p C) :
    Summing.Admissible T p C := by
  intro k u v a ha
  change Real.rpow (Summing.poweredNumerator T u v a p) (1/p) ≤
    C*Summing.ordinaryDenominator u v a p
  let B := ∑ e : Edge V, edgeWeight e
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => dist_nonneg
  apply sampling_error_remove _ C _ B p ((∑ i, a i)^(1/p))
  intro m hm
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hb : Summing.Admissible (fun t : sampleSupport o m => (T ∘ ambientLabel o m) t.val) p C := by
    convert h m using 1
    funext t
    exact congrArg T (ambientLabel_eq o m t)
  exact sampling_finite_support_bound (sampleSupport o m) (sampleSupportPoint o m)
    T (T ∘ ambientLabel o m) (fiberMass o) (fiberMass_nonneg o) (fiberMass_sum_one o)
    (fun x t ht => congrArg T (ambientLabel_eq_on_support o m x t ht))
    (tupleMass_mem_support o m) B hB weightedCube_diameter (fiberMass_coupled o)
    p C hp hC hb u v a ha

variable (o : V) (m : ℕ) [NeZero m]

def imageEmbedding (t : sampleSupport o m) : PiLp 1 (fun _ : Fin m × Edge V => ℝ) :=
  sampleEmbedding m t.val

def parityImage : Set (PiLp 1 (fun _ : Fin m × Edge V => ℝ)) := Set.range (imageEmbedding o m)

omit [NeZero m] in
theorem parityImage_finite : (parityImage o m).Finite := by
  classical
  letI : Fintype (sampleSupport o m) := Fintype.ofFinite _
  exact Set.finite_range _

def imagePick (a : parityImage o m) : sampleSupport o m := Classical.choose a.property

omit [NeZero m] in
theorem imagePick_eq (a : parityImage o m) : imageEmbedding o m (imagePick o m a) = a.val :=
  Classical.choose_spec a.property

def embedInImage (t : sampleSupport o m) : parityImage o m :=
  ⟨imageEmbedding o m t, t, rfl⟩

theorem embedInImage_lipschitz : LipschitzWith 1 (embedInImage o m) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one,one_mul,Subtype.dist_eq,embedInImage,imageEmbedding,sampleEmbedding_dist,le_refl]

theorem imagePick_embed (t : sampleSupport o m) : imagePick o m (embedInImage o m t) = t := by
  apply Subtype.ext
  apply sampleTuple_metric_eq_zero
  rw [← sampleEmbedding_dist m]
  change dist (imageEmbedding o m (imagePick o m (embedInImage o m t))) (imageEmbedding o m t) = 0
  rw [imagePick_eq]
  exact dist_self _

def parityImageLabel : parityImage o m → V := sampleLabel o m ∘ imagePick o m

theorem parityImageLabel_lipschitz : LipschitzWith 1 (parityImageLabel o m) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  change dist (sampleLabel o m (imagePick o m a)) (sampleLabel o m (imagePick o m b)) ≤ _
  rw [NNReal.coe_one,one_mul]
  calc
    _ ≤ dist (imagePick o m a) (imagePick o m b) := by
      simpa only [NNReal.coe_one,one_mul] using (sampleLabel_lipschitz o m).dist_le_mul _ _
    _ = dist a b := by
      rw [Subtype.dist_eq, ← sampleEmbedding_dist m]
      change dist (imageEmbedding o m (imagePick o m a)) (imageEmbedding o m (imagePick o m b)) = _
      rw [imagePick_eq,imagePick_eq]
      rfl

/-- Exact recovery on finite labels by actual finite subsets of finite
dimensional ℓ₁ spaces, with genuine contractions into the labels. -/
theorem finite_l1_admissible_recovery (o : V) (T : V → Y) (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ (ι : Type u) [Fintype ι] (s : Set (PiLp 1 (fun _ : ι => ℝ))),
      s.Finite → ∀ (F : s → V), LipschitzWith 1 F →
      Summing.Admissible (T ∘ F) p C) : Summing.Admissible T p C := by
  apply parity_label_admissible o T p C hp hC
  intro n inst
  have H := h (Fin n × Edge V) (parityImage o n) (parityImage_finite o n)
    (parityImageLabel o n) (parityImageLabel_lipschitz o n)
  have H' := Summing.admissible_precompose (T ∘ parityImageLabel o n) (embedInImage o n)
    (embedInImage_lipschitz o n) p C (by linarith) hC H
  convert H' using 1
  funext t
  exact congrArg T (congrArg (sampleLabel o n) (imagePick_embed o n t).symm)

end
end FarmerJohnson.ParityFibers
#print axioms FarmerJohnson.ParityFibers.parity_label_admissible
#print axioms FarmerJohnson.ParityFibers.parityImage_finite
#print axioms FarmerJohnson.ParityFibers.imagePick_eq
#print axioms FarmerJohnson.ParityFibers.embedInImage_lipschitz
#print axioms FarmerJohnson.ParityFibers.imagePick_embed
#print axioms FarmerJohnson.ParityFibers.parityImageLabel_lipschitz
#print axioms FarmerJohnson.ParityFibers.finite_l1_admissible_recovery

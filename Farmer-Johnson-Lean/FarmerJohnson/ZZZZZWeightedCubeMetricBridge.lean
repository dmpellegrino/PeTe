import FarmerJohnson.ZZZZWeightedCubeTransfer
import FarmerJohnson.GeneralSummingExactNorm
import FarmerJohnson.ZZZZZZWeightedBlock
import FarmerJohnson.SamplingMetric

/-! The weighted cube transfer in the actual metric-space summing API,
including the averaged metric on finite samples of weighted blocks. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.Summing

variable {α β J : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [Fintype J]

/-- The powered and unpowered scalar denominators are related by the
exact p-th power, for nonnegative finite test weights. -/
theorem ordinaryDenominator_rpow_eq_powered (x y : J → α) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp : 0 < p) :
    (ordinaryDenominator x y a p)^p = poweredDenominator x y a p := by
  let D := ordinaryDenominator x y a p
  let P := poweredDenominator x y a p
  have hD : 0 ≤ D := ordinaryDenominator_nonneg x y a ha p hp
  have hbP := scalarValues_bddAbove x y a ha p hp.le id (fun _ _ _ h => h)
  have hbD := scalarValues_bddAbove x y a ha p hp.le (fun r => Real.rpow r (1/p))
    (fun _ _ h h' => Real.rpow_le_rpow h h' (by positivity))
  have hP : 0 ≤ P := (poweredScalarSum_nonneg x y a ha p (fun _ => 0)).trans
    (le_csSup hbP ⟨⟨fun _ => 0,constant_scalar_lipschitz 0⟩,rfl⟩)
  have hDP : D ≤ P^(1/p) := by
    apply csSup_le (scalarValues_nonempty _ _ _ _ _)
    rintro _ ⟨g,rfl⟩
    exact Real.rpow_le_rpow (poweredScalarSum_nonneg x y a ha p g.val)
      (le_csSup hbP ⟨g,rfl⟩) (by positivity)
  have hPD : P ≤ D^p := by
    apply csSup_le (scalarValues_nonempty _ _ _ _ _)
    rintro _ ⟨g,rfl⟩
    let v := poweredScalarSum x y a p g.val
    have hv : 0 ≤ v := poweredScalarSum_nonneg x y a ha p g.val
    have hroot : v^(1/p) ≤ D := le_csSup hbD ⟨g,rfl⟩
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hv _) hroot hp.le
    rw [← Real.rpow_mul hv,one_div_mul_cancel hp.ne',Real.rpow_one] at h
    exact h
  change D^p=P
  apply le_antisymm _ hPD
  have h := Real.rpow_le_rpow hD hDP hp.le
  rwa [← Real.rpow_mul hP,one_div_mul_cancel hp.ne',Real.rpow_one] at h

omit [Fintype J] in
theorem admissible_iff_powered_rpow (S : α → β) (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C) :
    Admissible S p C ↔ PoweredAdmissible S p (C^p) := by
  constructor
  · intro h k x y a ha
    let N := poweredNumerator S x y a p
    let D := ordinaryDenominator x y a p
    have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg dist_nonneg _)
    have hD := ordinaryDenominator_nonneg x y a ha p hp
    have hmain : N^(1/p) ≤ C*D := h k x y a ha
    have H := Real.rpow_le_rpow (Real.rpow_nonneg hN _) hmain hp.le
    rw [← Real.rpow_mul hN,one_div_mul_cancel hp.ne',Real.rpow_one,Real.mul_rpow hC hD,
      ordinaryDenominator_rpow_eq_powered x y a ha p hp] at H
    exact H
  · intro h k x y a ha
    let N := poweredNumerator S x y a p
    let D := ordinaryDenominator x y a p
    have hN : 0 ≤ N := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg dist_nonneg _)
    have hD := ordinaryDenominator_nonneg x y a ha p hp
    have hmain : N ≤ C^p * poweredDenominator x y a p := h k x y a ha
    rw [← ordinaryDenominator_rpow_eq_powered x y a ha p hp,← Real.mul_rpow hC hD] at hmain
    have H := Real.rpow_le_rpow hN hmain (by positivity : 0 ≤ 1/p)
    rw [← Real.rpow_mul (mul_nonneg hC hD),mul_one_div_cancel hp.ne',Real.rpow_one] at H
    exact H

end FarmerJohnson.Summing

namespace FarmerJohnson.WeightedInterpolation
open Summing
variable {H Y α : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PseudoMetricSpace α]

/-- Transfer to any metric realization of a weighted cube (coordinates
already indexed by Fin n). -/
theorem metric_weightedCube_poweredAdmissible {n : ℕ} (U : H →ₗ[ℝ] Y) (p C : ℝ)
    (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U p C)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (e : Vertices n ≃ α) (he : ∀ x y, dist (e x) (e y)=weightedDist w x y)
    (F : α → H) (hF : LipschitzWith 1 F) : PoweredAdmissible (U ∘ F) p C := by
  let A := F ∘ e
  have hA : edgeBound w A := by
    intro j x y h
    have hh : ‖A x-A y‖ ≤ weightedDist w x y := by
      simpa only [A,Function.comp_apply,dist_eq_norm,NNReal.coe_one,one_mul,he] using hF.dist_le_mul (e x) (e y)
    apply hh.trans
    unfold weightedDist
    rw [Finset.sum_eq_single j]
    · split
      · exact (hw j).le
      · exact le_rfl
    · intro i hi hij
      rw [h i hij,if_pos rfl]
    · simp
  intro k x y a ha
  have H := weighted_cube_powered_bound U p C hp hC (hOrd k) w hw A hA a ha
    (e.symm ∘ x) (e.symm ∘ y)
  have hden : poweredWeakDenominator w a p (e.symm ∘ x) (e.symm ∘ y) ≤
      poweredDenominator x y a p := by
    unfold poweredWeakDenominator poweredDenominator
    apply csSup_le (poweredScalarValues_nonempty w (fun i => (hw i).le) _ _ _ _)
    rintro _ ⟨g,rfl⟩
    let f : {f : α → ℝ // LipschitzWith 1 f} :=
      ⟨g.val ∘ e.symm, LipschitzWith.of_dist_le_mul (fun u v => by
        simp only [Function.comp_apply,Real.dist_eq,NNReal.coe_one,one_mul]
        have h := g.property (e.symm u) (e.symm v)
        rwa [← he,e.apply_symm_apply,e.apply_symm_apply] at h)⟩
    exact le_csSup (scalarValues_bddAbove _ _ _ ha p hp id (fun _ _ _ h => h)) ⟨f,rfl⟩
  have hh := H.trans (mul_le_mul_of_nonneg_left hden hC)
  simpa only [A,Function.comp_apply,Equiv.apply_symm_apply,poweredNumerator,dist_eq_norm,
    poweredDenominator,id] using hh

/-- The coordinate labels of a cube can be any finite type. -/
theorem metric_finiteWeightedCube_poweredAdmissible {ι : Type*} [Fintype ι]
    (U : H →ₗ[ℝ] Y) (p C : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U p C)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (e : (ι → Bool) ≃ α) (he : ∀ x y, dist (e x) (e y)=∑ i, if x i=y i then 0 else w i)
    (F : α → H) (hF : LipschitzWith 1 F) : PoweredAdmissible (U ∘ F) p C := by
  let E := Fintype.equivFin ι
  let e' : Vertices (Fintype.card ι) ≃ (ι → Bool) :=
    { toFun := fun v i => v (E i)
      invFun := fun v i => v (E.symm i)
      left_inv := by intro v; funext i; simp
      right_inv := by intro v; funext i; simp }
  let w' := w ∘ E.symm
  apply metric_weightedCube_poweredAdmissible U p C hp hC hOrd w'
    (fun i => hw (E.symm i)) (e'.trans e) _ F hF
  intro x y
  simp only [Equiv.trans_apply]
  rw [he,weightedDist]
  exact Fintype.sum_equiv E _ _ (fun i => by simp [e',w'])

end FarmerJohnson.WeightedInterpolation

namespace FarmerJohnson.Sampling
open Summing WeightedInterpolation
variable {ι : Type*} [Fintype ι]
variable {L m : ℕ} [NeZero m] {w : ι → ℝ} [Fact (∀ i, 0<w i)]

/-- Flatten all sample coordinates and their bit blocks. -/
def sampleBitsEquiv (L m : ℕ) (w : ι → ℝ) :
    (Fin m × (ι × Fin L) → Bool) ≃ SampleTuple (WeightedBlock.Cube L w) m where
  toFun u := ⟨fun r => ⟨fun i j => u (r,i,j)⟩⟩
  invFun u := fun ij => (u.val ij.1).val ij.2.1 ij.2.2
  left_inv u := by funext ij; rcases ij with ⟨r,i,j⟩; rfl
  right_inv u := by cases u with | mk u => rfl

theorem sampleBitsEquiv_dist (x y : Fin m × (ι × Fin L) → Bool) :
    dist (sampleBitsEquiv L m w x) (sampleBitsEquiv L m w y) =
      ∑ ij, if x ij=y ij then 0 else w ij.2.1/(m:ℝ) := by
  rw [sampleTuple_dist,averagedDist,Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [WeightedBlock.cube_dist,LatticeTransport.weightedDist,Fintype.sum_prod_type,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [CubeInvariant.hammingDist,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  change w i*(if x (r,i,j)=y (r,i,j) then 0 else 1)/(m:ℝ) =
    if x (r,i,j)=y (r,i,j) then 0 else w i/(m:ℝ)
  by_cases h : x (r,i,j)=y (r,i,j) <;> simp [h]

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem averageMap_lipschitzWith_one {W : Type*} [PseudoMetricSpace W]
    (b : W → H) (hb : LipschitzWith 1 b) :
    LipschitzWith 1 (averageMap (m := m) b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [NNReal.coe_one,one_mul,dist_eq_norm,averageMap,averageMap,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hm.le),← Finset.sum_sub_distrib,
    sampleTuple_dist,averagedDist,div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using hb.dist_le_mul (x.val j) (y.val j))

/-- Weighted repeated cube testing applies to every sample-average map
in the lattice construction. The output uses the manuscript's
unpowered summing constant C. -/
theorem sampleTuple_weightedCube_admissible (U : H →ₗ[ℝ] Y) (p C : ℝ)
    (hp : 0 < p) (hC : 0 ≤ C)
    (hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U p (C^p))
    (b : WeightedBlock.Cube L w → H) (hb : LipschitzWith 1 b) :
    Admissible (U ∘ averageMap (m := m) b) p C := by
  apply (admissible_iff_powered_rpow _ p C hp hC).mpr
  have hm : 0 < (m:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne m))
  exact metric_finiteWeightedCube_poweredAdmissible U p (C^p) hp.le (Real.rpow_nonneg hC _) hOrd
    (fun ij : Fin m × (ι × Fin L) => w ij.2.1/m)
    (fun ij => div_pos (Fact.out (p := ∀ i, 0<w i) ij.2.1) hm)
    (sampleBitsEquiv L m w) sampleBitsEquiv_dist _ (averageMap_lipschitzWith_one b hb)

end FarmerJohnson.Sampling
end

#print axioms FarmerJohnson.Summing.ordinaryDenominator_rpow_eq_powered
#print axioms FarmerJohnson.Summing.admissible_iff_powered_rpow
#print axioms FarmerJohnson.WeightedInterpolation.metric_weightedCube_poweredAdmissible
#print axioms FarmerJohnson.WeightedInterpolation.metric_finiteWeightedCube_poweredAdmissible
#print axioms FarmerJohnson.Sampling.sampleBitsEquiv_dist
#print axioms FarmerJohnson.Sampling.averageMap_lipschitzWith_one
#print axioms FarmerJohnson.Sampling.sampleTuple_weightedCube_admissible

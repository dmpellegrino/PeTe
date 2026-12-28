import FarmerJohnson.CKBumps
import FarmerJohnson.GeneralSummingExactNorm

/-! The actual finite sup-norm retract of C(K), with a linear
evaluation contraction and a linear isometric right inverse.
The ideal property gives equality of the genuine summing constants. -/
open scoped BigOperators ENNReal
namespace FarmerJohnson.CK
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {ι : Type*} [Fintype ι]

def evaluation (s : ι → K) : C(K,ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f i := f (s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CompactSpace K] [T2Space K] [Fintype ι] in
theorem evaluation_apply (s : ι → K) (f : C(K,ℝ)) (i : ι) :
    evaluation s f i = f (s i) := rfl

omit [T2Space K] in
theorem evaluation_lipschitz (s : ι → K) : LipschitzWith 1 (evaluation s) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg]
  intro i
  exact ContinuousMap.dist_apply_le_dist (s i)

def sectionMap (ψ : ι → C(K,ℝ)) : (ι → ℝ) →ₗ[ℝ] C(K,ℝ) where
  toFun z := ∑ i, z i • ψ i
  map_add' z w := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

omit [CompactSpace K] [T2Space K] in
theorem sectionMap_apply (ψ : ι → C(K,ℝ)) (z : ι → ℝ) (t : K) :
    sectionMap ψ z t = ∑ i, z i * ψ i t := by
  simp [sectionMap, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

omit [CompactSpace K] [T2Space K] in
theorem evaluation_section (s : ι → K) (ψ : ι → C(K,ℝ))
    (h1 : ∀ i, ψ i (s i) = 1)
    (hd : ∀ i j, i ≠ j → ∀ t, ψ i t = 0 ∨ ψ j t = 0) :
    Function.RightInverse (sectionMap ψ) (evaluation s) := by
  classical
  intro z
  funext i
  rw [evaluation_apply, sectionMap_apply, Finset.sum_eq_single i]
  · rw [h1, mul_one]
  · intro j _ hji
    have h0 : ψ j (s i) = 0 := (hd j i hji (s i)).resolve_right (by rw [h1]; norm_num)
    rw [h0,mul_zero]
  · simp

omit [T2Space K] in
theorem sectionMap_lipschitz (ψ : ι → C(K,ℝ)) (hu : ∀ i t, 0 ≤ ψ i t ∧ ψ i t ≤ 1)
    (hd : ∀ i j, i ≠ j → ∀ t, ψ i t = 0 ∨ ψ j t = 0) :
    LipschitzWith 1 (sectionMap ψ) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul,ContinuousMap.dist_le dist_nonneg]
  intro t
  by_cases H : ∃ i, ψ i t ≠ 0
  · obtain ⟨i,hi⟩ := H
    have h_eval (x : ι → ℝ) : sectionMap ψ x t = x i * ψ i t := by
      rw [sectionMap_apply, Finset.sum_eq_single i]
      · intro j _ hji
        rw [(hd j i hji t).resolve_right hi, mul_zero]
      · simp
    rw [h_eval z,h_eval w,Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (hu i t).1]
    calc
      _ ≤ |z i-w i| * 1 := mul_le_mul_of_nonneg_left (hu i t).2 (abs_nonneg _)
      _ ≤ dist z w := by rw [mul_one,← Real.dist_eq]; exact dist_le_pi_dist z w i
  · push_neg at H
    simp [sectionMap_apply,H,dist_nonneg]

omit [T2Space K] in
theorem sectionMap_dist (s : ι → K) (ψ : ι → C(K,ℝ))
    (hu : ∀ i t, 0 ≤ ψ i t ∧ ψ i t ≤ 1) (h1 : ∀ i, ψ i (s i) = 1)
    (hd : ∀ i j, i ≠ j → ∀ t, ψ i t = 0 ∨ ψ j t = 0)
    (z w : ι → ℝ) : dist (sectionMap ψ z) (sectionMap ψ w) = dist z w := by
  apply le_antisymm
  · simpa only [NNReal.coe_one,one_mul] using (sectionMap_lipschitz ψ hu hd).dist_le_mul z w
  · have h := (evaluation_lipschitz s).dist_le_mul (sectionMap ψ z) (sectionMap ψ w)
    rw [evaluation_section s ψ h1 hd z, evaluation_section s ψ h1 hd w,
      NNReal.coe_one,one_mul] at h
    exact h

/-- The finite-dimensional sup norm admits a linear isometric
right inverse of the actual evaluation map for each distinct family. -/
theorem exists_isometric_evaluation_section (s : ι ↪ K) :
    ∃ J : (ι → ℝ) →ₗ[ℝ] C(K,ℝ), Isometry J ∧
      Function.RightInverse J (evaluation s) := by
  obtain ⟨ψ,hu,h1,hd,_⟩ := exists_disjoint_bumps s
  exact ⟨sectionMap ψ,isometry_iff_dist_eq.mpr (sectionMap_dist s ψ hu h1 hd),
    evaluation_section s ψ h1 hd⟩

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Equality of the full extended-real Lipschitz summing constants,
including nonsumming maps, along actual finite evaluation. -/
theorem piLExtended_evaluation_eq (s : ι ↪ K) (U : (ι → ℝ) → Y) (p : ℝ) (hp : 0 < p) :
    Summing.piLExtended (U ∘ evaluation s) p = Summing.piLExtended U p := by
  apply le_antisymm
  · exact Summing.piLExtended_precompose U _ (evaluation_lipschitz s) p hp
  · obtain ⟨J,hJ,hr⟩ := exists_isometric_evaluation_section s
    have H := Summing.piLExtended_precompose (U ∘ evaluation s) J hJ.lipschitz p hp
    have he : (U ∘ evaluation s) ∘ J = U := by
      funext z
      exact congrArg U (hr z)
    rwa [he] at H

/-- Infinite compact Hausdorff K contains every finite sup-norm retract. -/
theorem infinite_ck_finite_retract [Infinite K] (n : ℕ) :
    ∃ P : C(K,ℝ) →ₗ[ℝ] (Fin n → ℝ), ∃ J : (Fin n → ℝ) →ₗ[ℝ] C(K,ℝ),
      LipschitzWith 1 P ∧ Isometry J ∧ Function.RightInverse J P := by
  let s : Fin n ↪ K := (⟨Fin.val,Fin.val_injective⟩ : Fin n ↪ ℕ).trans (Infinite.natEmbedding K)
  obtain ⟨J,hJ,hr⟩ := exists_isometric_evaluation_section s
  exact ⟨evaluation s,J,evaluation_lipschitz s,hJ,hr⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.evaluation_apply
#print axioms FarmerJohnson.CK.evaluation_lipschitz
#print axioms FarmerJohnson.CK.sectionMap_apply
#print axioms FarmerJohnson.CK.evaluation_section
#print axioms FarmerJohnson.CK.sectionMap_lipschitz
#print axioms FarmerJohnson.CK.sectionMap_dist
#print axioms FarmerJohnson.CK.exists_isometric_evaluation_section
#print axioms FarmerJohnson.CK.piLExtended_evaluation_eq
#print axioms FarmerJohnson.CK.infinite_ck_finite_retract

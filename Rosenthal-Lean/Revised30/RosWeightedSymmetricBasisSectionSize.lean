import RosWeightedSymmetricBasisCorollary
import RosWeightedSectionLower
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem symmetricModelSectionSize_proved (hp : 2 < p.toReal) :
    ∃ a : ℝ, 0 < a ∧ SymmetricModelSectionSize p a := by
  obtain ⟨a,ha,h⟩ := sectionDim_lower p hp
  refine ⟨a,ha,?_⟩
  intro n hn w hw hw1 hnorm
  let v : Fin n → ℝ := fun _ => w
  have hlow := h n hn v (fun _ => hw) (fun _ => hw1)
  have hS : ∑ i : Fin n,(v i)^2 = (n:ℝ)*w^2 := by simp [v,nsmul_eq_mul]
  have hh : (n:ℝ)*w^2 ≤ geomR p v := by
    unfold geomR
    rw [hS]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨V,hV⟩ := sectionDim_attained p v
  refine ⟨sectionDim p v,(mul_le_mul_of_nonneg_left hh ha.le).trans hlow,1,by norm_num,V,?_⟩
  simpa using hV
theorem RosenthalV48SymmetricBasis_corollary (hp : 2 < p.toReal)
    (K L c : ℝ) (hL : 1 ≤ L) (hc : 0 < c) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n : ℕ) (basis : Basis (Fin n) ℝ E), 0 < n →
      IsNormalizedKSymmetric basis K →
      (IsNormalizedKSymmetric basis K → SymmetricClassificationConclusion p E n L) →
      EuclideanReduction E L c →
      (∀ d : ℝ, 1 ≤ d →
        ENNReal.ofReal (b*symmetricBasisCost p.toReal n (symmetricBasisSectionDimension basis) d) ≤
        SpaceEmbeddingDimension p E d) ∧
      (∀ d : ℝ, 2*L ≤ d →
        SpaceEmbeddingDimension p E d ≤
          ENNReal.ofReal (B*symmetricBasisCost p.toReal n (symmetricBasisSectionDimension basis) d)) := by
  obtain ⟨a,ha,hsize⟩ := symmetricModelSectionSize_proved p hp
  exact RosenthalV48SymmetricBasis_corollary_conditional p hp K L a c hL ha hc hsize
#print axioms symmetricModelSectionSize_proved
#print axioms RosenthalV48SymmetricBasis_corollary
end
end RosWeighted

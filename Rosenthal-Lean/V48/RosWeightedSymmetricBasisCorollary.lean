import RosWeightedSymmetricBasisMaximal
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The actual maximal dimension of a distortion-two Euclidean section.
The basis is used only to provide the finite-dimensional bound for the search. -/
def symmetricBasisSectionDimension (b : Basis (Fin n) ℝ E) : ℕ :=
  Classical.choose (maximalEuclideanSection_exists b)

theorem symmetricBasisSectionDimension_spec (b : Basis (Fin n) ℝ E) :
    MaximalEuclideanSection E (symmetricBasisSectionDimension b) :=
  Classical.choose_spec (maximalEuclideanSection_exists b)

/-- Every occurrence of a minimum or maximum in the statement is now
defined: m(E,d) is the least embedding dimension (or infinity), and k(E) is
the largest two-Euclidean section dimension. JMST and the two FLM inputs are
explicit assumptions. -/
theorem RosenthalV48SymmetricBasis_corollary_conditional (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 2 < p.toReal) (K L a c : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hSize : SymmetricModelSectionSize p a) :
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
  obtain ⟨b,B,hb,hB,h⟩ := symmetricBasis_conditional_corollary p hp K L a c hL ha hc hSize
  refine ⟨b,B,hb,hB,?_⟩
  intro E instN instS n basis hn hSym hJMST hFLM
  exact h E n (symmetricBasisSectionDimension basis) basis hn hSym hJMST hFLM
    (symmetricBasisSectionDimension_spec basis)

#print RosenthalV48SymmetricBasis_corollary_conditional
#print axioms RosenthalV48SymmetricBasis_corollary_conditional
end
end RosWeighted

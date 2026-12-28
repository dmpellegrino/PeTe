import RosWeightedSymmetricBasisAssembly
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Least dimension for a prescribed distortion, with +infinity when no
finite-dimensional embedding exists. -/
def SpaceEmbeddingDimension (p : ℝ≥0∞) [Fact (1 ≤ p)] (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℝ) : ℝ≥0∞ :=
  sInf {t | ∃ N : ℕ, SpaceFits p E d N ∧ t=(N:ℝ≥0∞)}

theorem SpaceEmbeddingDimension_lower (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (d b : ℝ) (h : ∀ N : ℕ, SpaceFits p E d N → b ≤ (N:ℝ)) :
    ENNReal.ofReal b ≤ SpaceEmbeddingDimension p E d := by
  apply le_sInf
  intro t ht
  obtain ⟨N,hN,rfl⟩ := ht
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (h N hN)

theorem SpaceEmbeddingDimension_upper (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (d B : ℝ) (h : ∃ N : ℕ, SpaceFits p E d N ∧ (N:ℝ) ≤ B) :
    SpaceEmbeddingDimension p E d ≤ ENNReal.ofReal B := by
  obtain ⟨N,hN,hB⟩ := h
  have hh : SpaceEmbeddingDimension p E d ≤ (N:ℝ≥0∞) :=
    sInf_le ⟨N,hN,rfl⟩
  exact hh.trans (by simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hB)

theorem SpaceEmbeddingDimension_eq_find (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℝ)
    [DecidablePred (SpaceFits p E d)] (h : ∃ N : ℕ, SpaceFits p E d N) :
    SpaceEmbeddingDimension p E d = (Nat.find h : ℝ≥0∞) := by
  apply le_antisymm
  · exact sInf_le ⟨Nat.find h,Nat.find_spec h,rfl⟩
  · apply le_sInf
    intro t ht
    obtain ⟨N,hN,rfl⟩ := ht
    exact Nat.cast_le.mpr (Nat.find_min' h hN)

theorem symmetricBasis_conditional_minimum (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (L a c : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hSize : SymmetricModelSectionSize p a) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n k : ℕ), 0 < n →
      SymmetricClassificationConclusion p E n L →
      EuclideanReduction E L c → MaximalEuclideanSection E k →
      (∀ d : ℝ, 1 ≤ d → ENNReal.ofReal (b*symmetricBasisCost p.toReal n k d) ≤
        SpaceEmbeddingDimension p E d) ∧
      (∀ d : ℝ, 2*L ≤ d → SpaceEmbeddingDimension p E d ≤
        ENNReal.ofReal (B*symmetricBasisCost p.toReal n k d)) := by
  obtain ⟨b,B,hb,hB,h⟩ := symmetricBasis_conditional_bounds p hp L a c hL ha hc hSize
  refine ⟨b,B,hb,hB,?_⟩
  intro E instN instS n k hn hJMST hFLM hmax
  obtain ⟨hl,hu⟩ := h E n k hn hJMST hFLM hmax
  exact ⟨fun d hd => SpaceEmbeddingDimension_lower p d _ (hl d hd),
    fun d hd => SpaceEmbeddingDimension_upper p d _ (hu d hd)⟩

/-- Version explicitly phrased with a normalized K-symmetric basis and the
classification implication as an external theorem. E may be any real Lp
subspace on which those two external results are supplied. -/
theorem symmetricBasis_conditional_corollary (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (K L a c : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (hc : 0 < c)
    (hSize : SymmetricModelSectionSize p a) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (n k : ℕ) (basis : Basis (Fin n) ℝ E), 0 < n →
      IsNormalizedKSymmetric basis K →
      (IsNormalizedKSymmetric basis K → SymmetricClassificationConclusion p E n L) →
      EuclideanReduction E L c → MaximalEuclideanSection E k →
      (∀ d : ℝ, 1 ≤ d → ENNReal.ofReal (b*symmetricBasisCost p.toReal n k d) ≤
        SpaceEmbeddingDimension p E d) ∧
      (∀ d : ℝ, 2*L ≤ d → SpaceEmbeddingDimension p E d ≤
        ENNReal.ofReal (B*symmetricBasisCost p.toReal n k d)) := by
  obtain ⟨b,B,hb,hB,h⟩ := symmetricBasis_conditional_minimum p hp L a c hL ha hc hSize
  refine ⟨b,B,hb,hB,?_⟩
  intro E instN instS n k basis hn hSym hJMST hFLM hmax
  exact h E n k hn (hJMST hSym) hFLM hmax

#print axioms SpaceEmbeddingDimension_eq_find
#print axioms symmetricBasis_conditional_minimum
#print axioms symmetricBasis_conditional_corollary
end
end RosWeighted

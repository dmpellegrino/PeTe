import FarmerJohnson.ZZZZZIntegralGlobalCounterexample

/-! The usual measure-space inclusion from L∞ into Lq is a contraction
for probability measure. Therefore the actual global graph obstruction
admits no Lipschitz factorization through any Lq when the range is its
target, or a Lipschitz retract of a larger target. -/
open scoped NNReal ENNReal
open MeasureTheory
namespace FarmerJohnson.IntegralBlock
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def linfToLp (q : ENNReal) (a : Lp ℝ ∞ μ) : Lp ℝ q μ :=
  ⟨a.val,Lp.antitone (μ:=μ) le_top a.property⟩

theorem linfToLp_contraction (q : ENNReal) [Fact (1 ≤ q)] :
    LipschitzWith 1 (linfToLp μ q) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [NNReal.coe_one,one_mul,Lp.dist_def,Lp.dist_def]
  change (eLpNorm ((a : Ω → ℝ)-(b : Ω → ℝ)) q μ).toReal ≤
    (eLpNorm ((a : Ω → ℝ)-(b : Ω → ℝ)) ∞ μ).toReal
  apply ENNReal.toReal_mono
  · rw [← eLpNorm_congr_ae (Lp.coeFn_sub a b)]
    exact Lp.eLpNorm_ne_top (a-b)
  · exact eLpNorm_le_eLpNorm_of_exponent_le le_top ((Lp.memLp a).1.sub (Lp.memLp b).1)

/-- The no-factorization conclusion for arbitrary finite q into the actual
ℓ₂ sum-valued target. -/
theorem obsMap_no_factorization (s : ObsNets)
    (hs : ¬ ∃ F : cZeroBlocks (E:=ObsE) → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : obsSet s, F a = obsMap s a)
    (q : ENNReal) [Fact (1 ≤ q)] :
    ¬ ∃ (A : obsSet s → Lp ℝ ∞ μ) (B : Lp ℝ q μ → lp (ObsTarget s) 2) (K L : ℝ≥0),
      LipschitzWith K A ∧ LipschitzWith L B ∧ ∀ x, B (linfToLp μ q (A x)) = obsMap s x := by
  letI : Countable (obsSet s) := (obsSet_compact_countable s).2.to_subtype
  letI : Nonempty (obsSet s) := ⟨wedgeEncode (obsScale s) (obsE s) none⟩
  rintro ⟨A,B,K,L,hA,hB,h⟩
  apply no_LInf_factorization_of_no_extension (μ:=μ) (obsSet s) (obsMap s) hs
  exact ⟨A,B ∘ linfToLp μ q,K,L,hA,by simpa using hB.comp (linfToLp_contraction μ q),h⟩

/-- The same obstruction persists when the target is embedded in a larger
metric space equipped with a Lipschitz left inverse. This formulation keeps
the requisite retraction explicit rather than making an unproved
reflexivity or bidual identification assumption. -/
theorem obsMap_no_factorization_retract (s : ObsNets)
    (hs : ¬ ∃ F : cZeroBlocks (E:=ObsE) → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : obsSet s, F a = obsMap s a)
    {Z : Type*} [PseudoMetricSpace Z] (J : lp (ObsTarget s) 2 → Z)
    (P : Z → lp (ObsTarget s) 2) (C : ℝ≥0) (hP : LipschitzWith C P)
    (hJP : ∀ y, P (J y) = y)
    (q : ENNReal) [Fact (1 ≤ q)] :
    ¬ ∃ (A : obsSet s → Lp ℝ ∞ μ) (B : Lp ℝ q μ → Z) (K L : ℝ≥0),
      LipschitzWith K A ∧ LipschitzWith L B ∧ ∀ x, B (linfToLp μ q (A x)) = J (obsMap s x) := by
  rintro ⟨A,B,K,L,hA,hB,h⟩
  apply obsMap_no_factorization μ s hs q
  refine ⟨A,P∘B,K,C*L,hA,hP.comp hB,?_⟩
  intro x
  exact (congrArg P (h x)).trans (hJP _)

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.linfToLp_contraction
#print axioms FarmerJohnson.IntegralBlock.obsMap_no_factorization
#print axioms FarmerJohnson.IntegralBlock.obsMap_no_factorization_retract

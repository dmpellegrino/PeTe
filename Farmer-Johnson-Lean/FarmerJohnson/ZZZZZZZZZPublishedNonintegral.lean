import FarmerJohnson.ZZZZZZZZScalarCZeroNonintegral
import FarmerJohnson.LpTwoReflexive
import FarmerJohnson.LpTwoSeparable
import FarmerJohnson.LipZeroIdentification
import FarmerJohnson.ExponentMonotonicity

/-! Literal nonintegrality theorem: compact countable scalar c₀ subset;
separable reflexive Banach target of Rademacher cotype two; one- and
two-summing; no extension even into the actual continuous bidual;
no canonical Lip₀-dual integral factorization at any finite q≥1. -/
open scoped BigOperators ENNReal NNReal
open MeasureTheory NormedSpace TopologicalSpace
namespace FarmerJohnson.IntegralBlock
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem obsTarget_complete (s : ObsNets) : CompleteSpace (lp (ObsTarget s) 2) := by
  letI (j : ℕ) : CompleteSpace (ObsTarget s j) := FiniteDimensional.complete ℝ (ObsTarget s j)
  infer_instance

theorem obsTarget_separable (s : ObsNets) : SeparableSpace (lp (ObsTarget s) 2) :=
  Bidual.lpTwo_separable (ObsTarget s)

theorem obsTarget_reflexive (s : ObsNets) :
    Function.Surjective (inclusionInDoubleDual ℝ (lp (ObsTarget s) 2)) :=
  Bidual.canonical_bidual_surjective (ObsTarget s)

theorem scalar_no_bidual_extension (s : ObsNets) (R : Set ScalarCZero)
    (T : R → lp (ObsTarget s) 2)
    (hbad : ¬ ∃ G : ScalarCZero → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L G ∧ ∀ x : R, G x = T x) :
    ¬ ∃ G : ScalarCZero → Dual ℝ (Dual ℝ (lp (ObsTarget s) 2)), ∃ L : ℝ≥0,
      LipschitzWith L G ∧ ∀ x : R, G x = inclusionInDoubleDual ℝ _ (T x) := by
  rintro ⟨G,L,hG,he⟩
  apply hbad
  refine ⟨(Bidual.retract (ObsTarget s)) ∘ G,L,by
    simpa using (Bidual.retract_lipschitz (ObsTarget s)).comp hG,?_⟩
  intro x
  change Bidual.retract (ObsTarget s) (G x) = T x
  rw [he x,Bidual.retract_left_inverse]

universe u

theorem published_nonintegral :
    ∃ s : ObsNets, ∃ R : Set ScalarCZero, ∃ T : R → lp (ObsTarget s) 2,
      IsCompact R ∧ R.Countable ∧ LipschitzWith 16 T ∧
      CompleteSpace (lp (ObsTarget s) 2) ∧ SeparableSpace (lp (ObsTarget s) 2) ∧
      Function.Surjective (inclusionInDoubleDual ℝ (lp (ObsTarget s) 2)) ∧
      Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 ∧
      Summing.piLExtended T 2 ≤ ENNReal.ofReal 16 ∧
      (∀ (n : ℕ) (x : Fin n → lp (ObsTarget s) 2),
        ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
          ∑ r : Fin n → Bool, ‖∑ i, Rademacher.sign (r i) • x i‖^2)) ∧
      (¬ ∃ G : ScalarCZero → Dual ℝ (Dual ℝ (lp (ObsTarget s) 2)), ∃ L : ℝ≥0,
        LipschitzWith L G ∧ ∀ x : R, G x = inclusionInDoubleDual ℝ _ (T x)) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ENNReal) [Fact (1 ≤ q)],
        ¬ ∃ (A : R → Lp ℝ ∞ μ)
          (B : Lp ℝ q μ → Dual ℝ (LipZero.Lip0Space (lp (ObsTarget s) 2))) (K L : ℝ≥0),
          LipschitzWith K A ∧ LipschitzWith L B ∧
          ∀ x, B (linfToLp μ q (A x)) = LipZero.evaluation _ (T x) := by
  obtain ⟨s,R,T,hcompact,hcount,hLip,hsum,hcotype,hbad,hfactor⟩ :=
    exists_scalar_cZero_nonintegral
  have ht := (Summing.piLExtended_exponent_mono T 1 2 (by norm_num) (by norm_num)).trans hsum
  exact ⟨s,R,T,hcompact,hcount,hLip,obsTarget_complete s,obsTarget_separable s,
    obsTarget_reflexive s,hsum,ht,hcotype,scalar_no_bidual_extension s R T hbad,hfactor⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.obsTarget_complete
#print axioms FarmerJohnson.IntegralBlock.obsTarget_separable
#print axioms FarmerJohnson.IntegralBlock.obsTarget_reflexive
#print axioms FarmerJohnson.IntegralBlock.scalar_no_bidual_extension
#print axioms FarmerJohnson.IntegralBlock.published_nonintegral

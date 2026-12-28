import FarmerJohnson.IntegralBlockUnion
open scoped NNReal ENNReal
open MeasureTheory
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {X Y Ω : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A countable-domain map admitting no Lipschitz extension cannot factor
through a real L∞ space by a Lipschitz map defined on the whole L∞. -/
theorem no_LInf_factorization_of_no_extension (S : Set X)
    [Countable S] [Nonempty S] (T : S → Y)
    (h : ¬ ∃ F : X → Y, ∃ K : ℝ≥0, LipschitzWith K F ∧ ∀ a : S, F a = T a) :
    ¬ ∃ (A : S → Lp ℝ ∞ μ) (B : Lp ℝ ∞ μ → Y) (K L : ℝ≥0),
      LipschitzWith K A ∧ LipschitzWith L B ∧ ∀ i, B (A i) = T i := by
  rintro ⟨A,B,K,L,hA,hB,hT⟩
  have ha (i j : S) : dist (A i) (A j) ≤ (K:ℝ)*dist i.val j.val :=
    hA.dist_le_mul i j
  obtain ⟨F,hF,hx⟩ := IntegralExtension.countable_factorization_extends
      (fun i : S => i.val) A K L B T ha hB hT
  exact h ⟨F,L*K,hF,hx⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.no_LInf_factorization_of_no_extension

/- Final quantitative constants from the verified weighted-terms interface. -/
import Qudit_V10_ResidualIntegrationClass
import Qudit_V10_MainIntegrationReduction
namespace QuditMainIntegration
open QuditResidualIntegration
noncomputable section
def universalConstant : ℝ := 2 * ((2 * Real.exp 1) * (2 * (24 * 384)))
theorem universalConstant_pos : 0 < universalConstant := by unfold universalConstant; positivity

theorem residual_of_weightedTerms384 (K : ℕ) (hK : 2 ≤ K) [Nonempty (Fin K)]
    (hW : WeightedTermsEstimate K 384) : ResidualEstimate K universalConstant := by
  have hm := missingClass_of_weightedTerms K hK 384 (by norm_num) hW
  have ht := transversal_of_missingClass K (24*384) hm
  have hr := rawResidual_of_transversal K hK (2*(24*384)) (by positivity) ht
  exact rawResidual_absorb K _ (by positivity) hr

theorem finite_upper_of_weightedTerms384 (K : ℕ) (hK : 2 ≤ K) [Nonempty (Fin K)]
    (hW : WeightedTermsEstimate K 384) (d : ℕ) (hd : 0 < d) :
    BHConstant K d ≤ universalConstant^d * (K:ℝ)^(((d:ℝ)+3)/4) :=
  constant_upper K hK universalConstant universalConstant_pos.le
    (residual_of_weightedTerms384 K hK hW) d hd

theorem beta_upper_of_weightedTerms384 (K : ℕ) (hK : 2 ≤ K) [Nonempty (Fin K)]
    (hW : WeightedTermsEstimate K 384) : beta K ≤ universalConstant * (K:ℝ)^(1/4:ℝ) :=
  beta_upper K hK universalConstant universalConstant_pos.le (residual_of_weightedTerms384 K hK hW)
#print axioms finite_upper_of_weightedTerms384
#print axioms beta_upper_of_weightedTerms384
end
end QuditMainIntegration

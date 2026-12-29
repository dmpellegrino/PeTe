/- End-to-end proof of the novel upper estimates in V10.
   No residual, representation, basis-change, or weighted estimate is assumed.
   The matching lower bound of Defant--Galicer is an external cited result. -/
import Qudit_V10_MainIntegrationFinalNumeric
import Qudit_V10_MainIntegrationWeightedAbsolute
namespace QuditMainIntegration
noncomputable section
theorem exact_degree_BH_upper (K d : ℕ) (hK : 2 ≤ K) (hd : 0 < d) :
    BHConstant K d ≤ universalConstant^d * (K:ℝ)^(((d:ℝ)+3)/4) := by
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) hK)
  exact finite_upper_of_weightedTerms384 K hK (weightedTerms_absolute K hK) d hd

theorem defant_galicer_upper (K : ℕ) (hK : 2 ≤ K) :
    beta K ≤ universalConstant * (K:ℝ)^(1/4:ℝ) := by
  letI : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) hK)
  exact beta_upper_of_weightedTerms384 K hK (weightedTerms_absolute K hK)

theorem defant_galicer_uniform_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K → beta K ≤ C * (K:ℝ)^(1/4:ℝ) :=
  ⟨universalConstant, universalConstant_pos, defant_galicer_upper⟩

#print axioms exact_degree_BH_upper
#print axioms defant_galicer_upper
#print axioms defant_galicer_uniform_upper
end
end QuditMainIntegration

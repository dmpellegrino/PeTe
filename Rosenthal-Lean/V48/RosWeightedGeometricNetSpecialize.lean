import RosWeightedGeometricNetSampling
open Finset
namespace RosWeighted
noncomputable section

theorem real_ListTailControl (p : ℝ) (hp : 2 < p) : ListTailControl p realSign := by
  unfold ListTailControl
  simpa only [listMoment,powerMoment,listSampleRows,realPhaseRow,Real.norm_eq_abs] using
    RosenthalV48_tail_real p hp

theorem complex_ListTailControl (p : ℝ) (hp : 2 < p) : ListTailControl p phaseScalar := by
  unfold ListTailControl
  simpa only [listMoment,powerMoment,listSampleRows,phaseRow] using
    RosenthalV48_tail_complex p hp

theorem real_sampling_conditional_gaussian (p beta : ℝ) (hp : 2 < p)
    (h : RowGaussianControl p beta realSign) : SamplingApproximation p beta realPhase := by
  exact sampling_conditional_gaussian p beta hp (by simp)
    realSign (by intro a; fin_cases a <;> simp [realSign]) (Equiv.swap 0 1)
    realSign_neg realPhase (by intro a; fin_cases a <;> simp [realPhase,realSign])
    (real_ListTailControl p hp) h

theorem complex_sampling_conditional_gaussian (p beta : ℝ) (hp : 2 < p)
    (h : RowGaussianControl p beta phaseScalar) : SamplingApproximation p beta complexPhase := by
  letI : FiniteDimensional ℝ ℂ := FiniteDimensional.of_fintype_basis Complex.basisOneI
  have hd : Module.finrank ℝ ℂ ≤ 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  exact sampling_conditional_gaussian p beta hp hd
    phaseScalar phaseScalar_norm phaseNeg phaseNeg_scalar complexPhase
    (by intro a; fin_cases a <;> simp [complexPhase,phaseScalar])
    (complex_ListTailControl p hp) h

#print axioms real_sampling_conditional_gaussian
#print axioms complex_sampling_conditional_gaussian
end
end RosWeighted

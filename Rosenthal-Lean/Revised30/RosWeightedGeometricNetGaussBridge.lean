import RosWeightedGeometricNetSpecialize
import RosWeightedGaussTransferComplexLaw

open Finset MeasureTheory
namespace RosWeighted
noncomputable section

theorem real_rowGaussianControl (p beta : ℝ) (hp : 2 < p)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ V : ℝ, 0 ≤ V → V ≤ 1 →
      |(∫ z, truncatedNormPower p H z ∂rosGaussianReal V)-beta*V^(p/2)| ≤ ε) :
    RowGaussianControl p beta realSign := by
  intro ε hε
  obtain ⟨H₀,hH₀,hH⟩ := hTail (ε/2) (by positivity)
  refine ⟨H₀,hH₀,?_⟩
  intro H hH'
  obtain ⟨c,hc,hconv⟩ := real_truncated_gaussian_uniform p H (ε/2) hp
    (hH₀.le.trans hH') (by positivity)
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact sum_nonneg fun i _ => div_nonneg (sum_nonneg fun x _ => by positivity) (Nat.cast_nonneg _)
  have hV' : V = ∑ i, finiteMean (fun x => (v i x)^2) := by
    simpa only [finiteMean,Real.norm_eq_abs,Real.rpow_two,sq_abs] using hV
  have hP' : P = ∑ i, finiteMean (fun x => |v i x|^p) := by
    simpa only [finiteMean,Real.norm_eq_abs] using hP
  have ha := hconv v s V P hV' hP' hV1 hPc
  have hb := hH H hH' V hV0 hV1
  have ht := abs_sub_le (finiteMean (fun ω : RealPhaseSpace I X =>
    truncatedNormPower p H (realPhaseRow v ω s))) (∫ z, truncatedNormPower p H z ∂rosGaussianReal V)
    (beta*V^(p/2))
  change |finiteMean (fun ω : RealPhaseSpace I X => truncatedNormPower p H (realPhaseRow v ω s)) -
    beta*V^(p/2)| ≤ ε
  linarith

theorem complex_rowGaussianControl (p beta : ℝ) (hp : 2 < p)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
      ∀ V : ℝ, 0 ≤ V → V ≤ 1 →
      |(∫ z, truncatedNormPower p H z ∂rosGaussianComplex V)-beta*V^(p/2)| ≤ ε) :
    RowGaussianControl p beta phaseScalar := by
  intro ε hε
  obtain ⟨H₀,hH₀,hH⟩ := hTail (ε/2) (by positivity)
  refine ⟨H₀,hH₀,?_⟩
  intro H hH'
  obtain ⟨c,hc,hconv⟩ := complex_truncated_gaussian_uniform p H (ε/2) hp
    (hH₀.le.trans hH') (by positivity)
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact sum_nonneg fun i _ => div_nonneg (sum_nonneg fun x _ => by positivity) (Nat.cast_nonneg _)
  have hV' : V = ∑ i, finiteMean (fun x => ‖v i x‖^2) := by
    simpa only [finiteMean,Real.rpow_two] using hV
  have hP' : P = ∑ i, finiteMean (fun x => ‖v i x‖^p) := hP
  have ha := hconv v s V P hV' hP' hV1 hPc
  have hb := hH H hH' V hV0 hV1
  have ht := abs_sub_le (finiteMean (fun ω : PhaseSpace I X =>
    truncatedNormPower p H (phaseRow v ω s))) (∫ z, truncatedNormPower p H z ∂rosGaussianComplex V)
    (beta*V^(p/2))
  change |finiteMean (fun ω : PhaseSpace I X => truncatedNormPower p H (phaseRow v ω s)) -
    beta*V^(p/2)| ≤ ε
  linarith

#print axioms real_rowGaussianControl
#print axioms complex_rowGaussianControl
end
end RosWeighted

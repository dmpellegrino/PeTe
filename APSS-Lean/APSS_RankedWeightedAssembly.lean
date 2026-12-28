import APSS_RankedNearComplete
import APSS_RankedFarComplete
open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- All three normalized blocks are assembled with the exact dependence on p,q,
    assuming only the weight inequalities from the manuscript. -/
theorem rankedGaussian_weighted_bound {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    {p q K : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hK : 0 < K)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hμmass : ∑ i, μ i ≤ 1) (hνmass : ∑ j, ν j ≤ 1)
    (hμineq : ∀ i j, (1/2:ℝ)*|A i j|^q*ν j ≤ μ i)
    (hνineq : ∀ i j, (1/2:ℝ)*|A i j|^(p/(p-1))*μ i ≤ ν j)
    (hD1 : gridSquareFunctionSup p q A ≤ 1)
    (hD2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j) ≤ 1)
    (hweak : ∀ j, ((∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))))^2*weakLogWeight (ν j) ≤ K^2) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      (256*Real.exp 1*(gaussianUniformConstant*(2+K*Real.sqrt 20)+3*K)+150) *
      ((p/(p-1))^(1/2+1/q)/(1-q/2)) := by
  let t := p/(p-1)
  let v := q/(q-1)
  let R := t^(1/2+1/q)/(1-q/2)
  have hq : 1 < q := hp.trans_le hpq
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨_,_,_,_,ht⟩ := mass_conjugate_parameters hpt hqv hpq hq2
  have ht1 : 1 ≤ t := by linarith
  have hsqrt : Real.sqrt t ≤ R := by
    rw [Real.sqrt_eq_rpow]
    have hInv : 0 ≤ 1/q := by positivity
    have hExp : (1:ℝ)/2 ≤ 1/2+1/q := le_add_of_nonneg_right hInv
    refine (Real.rpow_le_rpow_of_exponent_le ht1 hExp).trans ?_
    dsimp [R]
    exact le_div_self (by positivity) (by linarith) (by linarith)
  have hR : 1 ≤ R := (Real.one_le_sqrt.mpr ht1).trans hsqrt
  obtain ⟨N,hN,level,hl⟩ := rankedFar_levels_exist ν hν hνmass
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let col := fun j => (level j : ℕ)
  let r := fun i => weakLogWeight (μ i)
  let T := rankedBlock_nearPart A r col t
  let U := rankedBlock_lowerPart A r col t
  let W := rankedBlock_upperPart A r col
  obtain ⟨_,hT⟩ := rankedNear_weighted_bound hd A μ ν hμ hν hμmass hνmass level hl
    hp hpq hq2 hK hD1 hD2 hweak
  obtain ⟨hU,hW⟩ := rankedFar_complete hd A μ ν col hpt hpq hq2 hqv hμ hν hμmass hνmass
    hμineq hνineq (rankedFar_column_mass A hpt.left_pos hqv.left_pos hD1) hl
  have hpart : A = T+U+W := rankedBlock_partition A r col ht1
  have htri := rankedBlock_integral_three A T U W hpart hpt.left_pos hqv hT hU hW
  refine ⟨htri.1,htri.2.trans ?_⟩
  have hγt : gaussianMomentFactor t ≤ 2*Real.sqrt t := gaussianMomentFactor_le_two_sqrt ht1
  have hγq : gaussianMomentFactor q ≤ 1 := gaussianMomentFactor_le_one hqv.left_pos hq2.le
  have hUp : 2*gaussianMomentFactor t*gridSquareFunctionSup v t (fun j i=>A i j)+72 ≤ 4*R+72 := by
    have h0 : 0 ≤ gridSquareFunctionSup v t (fun j i=>A i j) := gridSquareFunctionSup_nonneg _ hqv.right_pos hpt.right_pos
    have H := mul_le_mul hγt hD2 h0 (by positivity : 0 ≤ 2*Real.sqrt t)
    nlinarith
  have hWp : 2*gaussianMomentFactor q*gridSquareFunctionSup p q A+72 ≤ 74 := by
    have h0 : 0 ≤ gridSquareFunctionSup p q A := gridSquareFunctionSup_nonneg _ hpt.left_pos hqv.left_pos
    have H := mul_le_mul hγq hD1 h0 (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  change 256*Real.exp 1*(gaussianUniformConstant*t^(1/2+1/q)/(1-q/2)*(2+K*Real.sqrt 20)+3*K)+
    (2*gaussianMomentFactor t*gridSquareFunctionSup v t (fun j i=>A i j)+72)+
    (2*gaussianMomentFactor q*gridSquareFunctionSup p q A+72) ≤ _
  calc
    _ ≤ 256*Real.exp 1*(gaussianUniformConstant*R*(2+K*Real.sqrt 20)+3*K)+(4*R+72)+74 := by
      rw [show gaussianUniformConstant*t^(1/2+1/q)/(1-q/2)=gaussianUniformConstant*R by dsimp [R]; ring]
      linarith
    _ ≤ _ := by
      change _ ≤ (256*Real.exp 1*(gaussianUniformConstant*(2+K*Real.sqrt 20)+3*K)+150)*R
      nlinarith [mul_nonneg (by positivity : 0 ≤ 256*Real.exp 1*(3*K)) (sub_nonneg.mpr hR)]

#print axioms rankedGaussian_weighted_bound
end
end APSS

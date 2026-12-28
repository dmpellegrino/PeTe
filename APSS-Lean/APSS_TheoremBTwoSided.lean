import APSS_TheoremBWeakColumnLower

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators
namespace APSS
noncomputable section

def theoremBLowerConstant : ℝ := min (gaussianMomentFactor 1) gaussianMaxLowerConstant / 3

theorem theoremBLowerConstant_pos : 0 < theoremBLowerConstant := by
  unfold theoremBLowerConstant
  exact div_pos (lt_min gaussianMomentFactor_one_pos gaussianMaxLowerConstant_pos) (by norm_num)

/-- The full lower estimate, with a uniform absolute positive constant. -/
theorem theoremB_subquadratic_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hq2 : q < 2) :
    theoremBLowerConstant * rankedGaussianScale p q A ≤
      ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let d := gridSquareFunctionSup p q A +
    gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)
  let l := rankedColumnNorm (2*q/(2-q)) A
  let c := min (gaussianMomentFactor 1) gaussianMaxLowerConstant
  let E := ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)
  have h1 : gaussianMomentFactor 1*d ≤ 2*E := theoremB_D1D2_lower A hp hq
  have h2 : gaussianMaxLowerConstant*l ≤ E := theoremB_L_lower A (by linarith) hq hq2
  have hd : 0 ≤ d := add_nonneg
    (gridSquareFunctionSup_nonneg A (by linarith) (by linarith))
    (gridSquareFunctionSup_nonneg _ (by positivity) (by positivity))
  have hl : 0 ≤ l := weakRankValue_nonneg _
  have H : c*d + c*l ≤ 3*E := by
    have h3 := (mul_le_mul_of_nonneg_right (min_le_left (gaussianMomentFactor 1) gaussianMaxLowerConstant) hd).trans h1
    have h4 := (mul_le_mul_of_nonneg_right (min_le_right (gaussianMomentFactor 1) gaussianMaxLowerConstant) hl).trans h2
    linarith
  change (c/3)*(d+l) ≤ E
  linarith

/-- Two-sided Theorem B in the full interior subquadratic regime. -/
theorem theoremB_subquadratic_two_sided {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) :
    theoremBLowerConstant * rankedGaussianScale p q A ≤
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      (rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2)))*rankedGaussianScale p q A :=
  ⟨theoremB_subquadratic_lower A hp (hp.trans_le hpq) hq2,
    rankedGaussian_homogeneous hd A hp hpq hq2⟩

/-- Two-sided Theorem B in the interior superquadratic regime. -/
theorem theoremB_superquadratic_two_sided {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    theoremBLowerConstant *
      (gridSquareFunctionSup p q A+gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)+
        rankedColumnNorm (2*p/(p-2)) (fun j i=>A i j)) ≤
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      (rankedGaussianC*(q^(1/2+1/(p/(p-1)))/(1-(p/(p-1))/2)))*
      (gridSquareFunctionSup p q A+gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)+
        rankedColumnNorm (2*p/(p-2)) (fun j i=>A i j)) := by
  refine ⟨?_,theoremB_superquadratic hd A hp hpq⟩
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := hp1.trans_le hpq
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  have ht : p/(p-1) < 2 := (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have H := theoremB_subquadratic_lower (fun j i=>A i j) hqv.symm.lt hpt.symm.lt ht
  unfold rankedGaussianScale at H
  rw [theoremB_double_conjugate hp1,theoremB_double_conjugate hq1,theoremB_dual_weak_exponent hp] at H
  rw [rankedFar_integral_transpose A hpt hqv]
  simpa only [add_comm (gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)) (gridSquareFunctionSup p q A)] using H

#print axioms theoremBLowerConstant_pos
#print axioms theoremB_subquadratic_lower
#print axioms theoremB_subquadratic_two_sided
#print axioms theoremB_superquadratic_two_sided

end
end APSS

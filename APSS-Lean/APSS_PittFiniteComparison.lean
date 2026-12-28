import APSS_GridUniformNormalization
import APSS_TheoremADualRegime
import APSS_SquareComparison
import APSS_TheoremAEndpoints
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem pitt_dualSup_grid_eq {m n : ℕ} (A : Fin m → Fin n → ℝ) (p q : ℝ) :
    matrixDualSup q p (fun j i => A i j) = gridSquareFunctionSup p q A := by
  have H : (fun b : MatrixTestBall n p => matrixDualTest q (fun j i=>A i j) b.val) =
    fun b : MatrixTestBall n p => (∑ i, (rowSquare A b.val i)^q)^(1/q) := by
    funext x
    unfold matrixDualTest rowSquare
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    have E : (∑ j, (x.val j*A i j)^2) = ∑ j, (A i j*x.val j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]
    rw [E]
    congr 1
    ring
  unfold matrixDualSup gridSquareFunctionSup
  rw [H]

theorem pitt_DOne_grid_eq {m n : ℕ} (A : Fin m → Fin n → ℝ) (p q : ℝ) :
    matrixDOne p q A = gridSquareFunctionSup p q A :=
  pitt_dualSup_grid_eq A p q

theorem pitt_grid_le_operator {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    gridSquareFunctionSup p q A ≤ matrixOperator p q A / khLower := by
  have hq0 : 0 < q := by linarith
  have hD := gridSquareFunctionSup_nonneg A hp hq0
  have hM := matrixOperator_nonneg hp hq0 A
  unfold gridSquareFunctionSup
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have H := square_comparison_finite_p A p q (matrixOperator p q A) hq hM
      (fun y hy => by
        rw [matrixOperator_pow hp hq0]
        exact le_csSup (matrixPowerSup_bdd hp hq0.le A) ⟨⟨y,hy⟩,rfl⟩)
      x.val x.property
  have E (i : Fin m) : (rowSquare A x.val i)^q = (∑ j, (A i j*x.val j)^2)^(q/2) := by
    unfold rowSquare
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  simp_rw [E]
  have h' := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, (∑ j, (A i j*x.val j)^2)^(q/2))
      H (by positivity : 0 ≤ 1/q)
  rwa [← Real.rpow_mul (div_nonneg hM khLower_pos.le),mul_one_div_cancel hq0.ne',Real.rpow_one] at h'

theorem pitt_Dsum_le_operator {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A ≤
      2*matrixOperator p q A/khLower := by
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have h1 := pitt_grid_le_operator A hpt.left_pos hqv.lt.le
  have h2 := pitt_grid_le_operator (fun j i => A i j) hqv.right_pos hpt.symm.lt.le
  rw [← theoremA_operator_dual A hpt hqv] at h2
  rw [pitt_DOne_grid_eq A p q, pitt_dualSup_grid_eq (fun j i=>A i j) (q/(q-1)) (p/(p-1))]
  rw [mul_div_assoc]
  linarith
#print axioms pitt_dualSup_grid_eq
#print axioms pitt_DOne_grid_eq
#print axioms pitt_grid_le_operator
#print axioms pitt_Dsum_le_operator
end
end APSS

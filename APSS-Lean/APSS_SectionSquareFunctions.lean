import APSS_GridUniformNormalization
import APSS_SectionEquality

open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem squareFunction_power_eq {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gridSquareFunctionSup p q A ^ q =
      matrixPowerSup (p/2) (q/2) (fun i j => (A i j)^2) := by
  let D := gridSquareFunctionSup p q A
  let C := matrixPowerSup (p/2) (q/2) (fun i j => (A i j)^2)
  have hD : 0 ≤ D := gridSquareFunctionSup_nonneg A hp hq
  have hp2 : 0 < p/2 := by positivity
  have hq2 : 0 < q/2 := by positivity
  have hC : 0 ≤ C := matrixPowerSup_nonneg hp2 hq2 _
  have hsqrt (z : ℝ) (hz : 0 ≤ z) (r : ℝ) : (Real.sqrt z)^r = z^(r/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hz]
    congr 1
    ring
  have hsq (z r : ℝ) : |z^2|^(r/2) = |z|^r := by
    rw [abs_pow,← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  apply le_antisymm
  · have HH : D ≤ C^(1/q) := by
      unfold D gridSquareFunctionSup
      letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨x,rfl⟩
      let y : MatrixTestBall n (p/2) := ⟨fun j => (x.val j)^2,by
        simp_rw [hsq]; exact x.property⟩
      have H := le_csSup (matrixPowerSup_bdd hp2 hq2.le (fun i j => (A i j)^2))
        (Set.mem_range_self y)
      have he (i : Fin m) : (rowSquare A x.val i)^q =
          matrixRowPower (q/2) (fun j => (A i j)^2) y.val := by
        unfold rowSquare matrixRowPower
        rw [hsqrt _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
        have he' : (∑ j, (A i j*x.val j)^2) = ∑ j, (A i j)^2*y.val j := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [y]
          ring
        rw [← he',abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
      have Hsum : (∑ i, (rowSquare A x.val i)^q) ≤ C := by
        simp_rw [he]
        exact H
      exact Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)) Hsum (by positivity)
    have H := Real.rpow_le_rpow hD HH hq.le
    rw [← Real.rpow_mul hC,one_div_mul_cancel hq.ne',Real.rpow_one] at H
    exact H
  · unfold matrixPowerSup
    letI : Nonempty (MatrixTestBall n (p/2)) := ⟨matrixTestZero n (p/2) hp2⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    let x := fun j => Real.sqrt |y.val j|
    have hx : ∑ j, |x j|^p ≤ 1 := by
      simp_rw [x,abs_of_nonneg (Real.sqrt_nonneg _),hsqrt _ (abs_nonneg _)]
      exact y.property
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (gridSquareFunctionSup_test_power A hp hq x hx)
    unfold matrixRowPower rowSquare
    rw [hsqrt _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    apply Real.rpow_le_rpow (abs_nonneg _) _ hq2.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_pow]
    simp [x,Real.sq_sqrt (abs_nonneg _)]

/-- Exact square-function identity (d1), for arbitrary positive finite exponents. -/
theorem squareFunction_operator_eq {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    gridSquareFunctionSup p q A ^ 2 =
      matrixOperator (p/2) (q/2) (fun i j => (A i j)^2) := by
  unfold matrixOperator
  rw [← squareFunction_power_eq A hp hq, ← Real.rpow_mul (gridSquareFunctionSup_nonneg A hp hq),
      show q*(1/(q/2)) = 2 by field_simp]
  exact (Real.rpow_two _).symm

theorem section_squareFunction_eq (A : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    (⨆ n : ℕ, ENNReal.ofReal (gridSquareFunctionSup p q (fun (i j : Fin n) => A i j)^2)) =
      infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) := by
  unfold infiniteSectionNorm
  exact iSup_congr (fun n => congrArg ENNReal.ofReal (squareFunction_operator_eq _ hp hq))

#print axioms squareFunction_power_eq
#print axioms squareFunction_operator_eq
#print axioms section_squareFunction_eq
end
end APSS

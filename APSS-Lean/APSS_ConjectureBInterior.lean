import APSS_ConjectureBelowDiagonal
import APSS_TheoremBTwoSided
import APSS_TheoremBCrossingInterior
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The complete scale of Theorem B for finite interior exponents. -/
def conjectureB_interiorScale {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  if q < p then conjectureB_squareScale p q A
  else if q < 2 then rankedGaussianScale p q A
  else if 2 < p then
    conjectureB_squareScale p q A + rankedColumnNorm (2*p/(p-2)) (fun j i => A i j)
  else theoremBCrossingScale p q A

/-- Every interior case of Conjecture 1 in a single statement. The only
external estimate required is LS in the crossing region. -/
theorem conjectureB_all_interior {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hLS : p ≤ 2 → 2 ≤ q → LSFiniteCrossingUpper p q) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (A : Fin m → Fin n → ℝ),
      c * conjectureB_interiorScale p q A ≤
        (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C * conjectureB_interiorScale p q A := by
  by_cases hqp : q < p
  · obtain ⟨c,C,hc,hC,H⟩ := conjectureB_below_diagonal hq hqp
    refine ⟨c,C,hc,hC,?_⟩
    intro m n hm hn A
    letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    simpa [conjectureB_interiorScale,hqp] using H m n A
  have hpq : p ≤ q := le_of_not_gt hqp
  have hG : 0 ≤ rankedGaussianC := by
    unfold rankedGaussianC
    positivity [rankedGaussianK_pos,gaussianUniformConstant_nonneg]
  by_cases hq2 : q < 2
  · refine ⟨theoremBLowerConstant,rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2)),
        theoremBLowerConstant_pos,?_,?_⟩
    · exact mul_nonneg hG (div_nonneg (Real.rpow_nonneg (by positivity) _) (by linarith))
    · intro m n hm hn A
      simpa [conjectureB_interiorScale,hqp,hq2] using
        theoremB_subquadratic_two_sided (Nat.mul_pos hm hn) A hp hpq hq2
  by_cases hp2 : 2 < p
  · refine ⟨theoremBLowerConstant,rankedGaussianC*(q^(1/2+1/(p/(p-1)))/(1-(p/(p-1))/2)),
        theoremBLowerConstant_pos,?_,?_⟩
    · have ht : p/(p-1) < 2 := (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
      exact mul_nonneg hG (div_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith))
    · intro m n hm hn A
      simpa [conjectureB_interiorScale,hqp,hq2,hp2,conjectureB_squareScale] using
        theoremB_superquadratic_two_sided (Nat.mul_pos hm hn) A hp2 hpq
  obtain ⟨c,C,hc,hC,H⟩ := theoremB_crossing_two_sided_of_LS hp
    (le_of_not_gt hp2) (le_of_not_gt hq2) (hLS (le_of_not_gt hp2) (le_of_not_gt hq2))
  refine ⟨c,C,hc,hC,?_⟩
  intro m n hm hn A
  simpa [conjectureB_interiorScale,hqp,hq2,hp2] using H m n hm hn A

#print axioms conjectureB_all_interior
end
end APSS

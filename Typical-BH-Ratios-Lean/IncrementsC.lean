import PhaseC
import ProcessLp
import MetricC
namespace TypicalBH
open MeasureTheory Real Radial Torus
noncomputable section
variable {n m : ℕ}

def weightsC (m : ℕ) (x : Fin n → ℝ) (i : ↥(full m n)) : ℂ :=
  phaseC x i / (√((full m n).card:ℝ) : ℂ)

def fieldC (x : Fin n → ℝ) (a : Coeff (full m n)) : ℂ :=
  ∑ i, a i * weightsC m x i

lemma fieldNormC (x : Fin n → ℝ) (a : Coeff (full m n)) :
    ‖fieldC x a‖ = ‖∑ i, a i * phaseC x i‖ / √((full m n).card:ℝ) := by
  simp only [fieldC, weightsC, ← mul_div_assoc, ← Finset.sum_div, norm_div,
    Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _)]

theorem fieldUnitC [NeZero n] (m : ℕ) (x : Fin n → ℝ) :
    (∫ a : Coeff (full m n), ‖fieldC x a‖^2 ∂gaussian (Coeff (full m n))) = 1 := by
  unfold fieldC
  rw [linearIsoC]
  have hp : 0 < ((full m n).card:ℝ) := by rw [← Fintype.card_coe]; positivity
  simp only [weightsC, phaseC, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), div_pow, sq_sqrt hp.le, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  field_simp

theorem fieldIncrementC (m : ℕ) (x y : Fin n → ℝ) :
    (∫ a : Coeff (full m n), ‖fieldC x a - fieldC y a‖^2 ∂gaussian (Coeff (full m n))) ≤
      (m:ℝ)*(m+n)/(n*(n+1):ℝ) * ∑ j, (x j-y j)^2 := by
  simp only [fieldC, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [linearIsoC]
  refine le_trans ?_ (phaseMetric m n (fun j => x j-y j))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [weightsC, weightsC, ← sub_div, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), div_pow, sq_sqrt (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [mul_sub, Finset.sum_sub_distrib]
  conv_rhs => rw [← sq_abs]
  unfold phaseC
  exact pow_le_pow_left₀ (norm_nonneg _) (chordMetric _ _) 2

theorem continuousFieldC (a : Coeff (full m n)) :
    Continuous (fun x => fieldC x a) := by
  unfold fieldC weightsC phaseC
  fun_prop

theorem fieldLinearC (x : Fin n → ℝ) (a b : Coeff (full m n)) (c : ℂ) :
    fieldC x (c • a + b) = c * fieldC x a + fieldC x b := by
  simp [fieldC, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

#print axioms fieldNormC
#print axioms fieldUnitC
#print axioms fieldIncrementC
#print axioms continuousFieldC
#print axioms fieldLinearC
end
end TypicalBH


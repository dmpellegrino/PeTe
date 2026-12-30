import Operator62
import OrbitBound62
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n m : ℕ} {p κ Z : ℝ}

def weightedPair62 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  (∫ y, powerDual κ (eval y P) * eval y (weightedOp62 p P) ∂bergmanLaw n p).re

theorem normalized_average62 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    weightedPair62 p κ P ≤ 2*jointDeficit p (polynomialDensity κ P) +
      multiplierConstant*log (exp 1/(p-1)) :=
  (weighted_identity62 hp (hp.trans_le hk) P).trans_le (average62 hp hk hu P hm hn)

theorem weighted_scale62 (p : ℝ) {c : ℂ} (hc : c ≠ 0) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (weightedOp62 p (C c * P)) = c * eval y (weightedOp62 p P) := by
  have he : (C c * P).support = P.support := by
    ext a
    simp [MvPolynomial.mem_support_iff,coeff_C_mul,hc]
  rw [weightedOp62,weightedOp62,multi_eval62,multi_eval62,he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,eval_monomial,coeff_C_mul]
  ring

theorem averaged_multiplier62 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) (hz : 0 < Z) :
    weightedPair62 p κ P / Z ≤ 2*jointDeficit p (fun y => polynomialDensity κ P y / Z) +
      multiplierConstant*log (exp 1/(p-1)) := by
  have hc : ((Z ^ (-1/κ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos hz _).ne'
  have h := hp.trans_le hk
  have e : weightedPair62 p κ (normPoly61 κ Z P) = weightedPair62 p κ P / Z := by
    unfold weightedPair62 normPoly61
    simp_rw [if_pos hz,weighted_scale62 p hc,map_mul,eval_C,dualScale61 h,factor61 h hz]
    rw [integral_const_mul,Complex.re_ofReal_mul,div_eq_inv_mul]
  have hm' : (normPoly61 κ Z P).IsHomogeneous m := by
    rw [normPoly61,if_pos hz]
    simpa using (isHomogeneous_C (Fin n) ((Z ^ (-1/κ) : ℝ) : ℂ)).mul hm
  have t := normalized_average62 hp hk hu _ hm' (normPoly61_mass hp h P hn)
  rw [e,show polynomialDensity κ (normPoly61 κ Z P) = _ from funext (normPoly61_density h hz P)] at t
  exact t

#print axioms averaged_multiplier62
end Helson

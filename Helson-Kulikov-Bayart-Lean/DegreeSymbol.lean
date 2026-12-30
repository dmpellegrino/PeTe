import DiskRotation
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n m : ℕ} {p κ : ℝ}

def degreeSymbol (w : ℕ → ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∑ a ∈ P.support, monomial a ((w a.degree : ℂ) * coeff a P)

def logMultiplier (P : MvPolynomial (Fin n) ℂ) :=
  degreeSymbol (fun k => Real.log (1+k)) P

def dualCoeff (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (a : Fin n →₀ ℕ) :=
  ∫ y, (powerDual κ (eval y P) * eval y (monomial a (coeff a P))).re ∂bergmanLaw n p

theorem symbol_eval (w : ℕ → ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (degreeSymbol w P) =
      ∑ a ∈ P.support, (w a.degree : ℂ) * eval y (monomial a (coeff a P)) := by
  rw [degreeSymbol,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,eval_monomial,mul_assoc]

theorem symbol_radial (P : MvPolynomial (Fin n) ℂ) (s : ℝ) (y : Fin n → ℂ) :
    eval y (degreeSymbol (fun k => Real.exp (k*(-s))) P) = radialEval P s y := by
  rw [symbol_eval,radialEval,eval_eq _ P]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,Real.exp_nat_mul,Complex.ofReal_pow]
  simp only [mul_pow,Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,Finsupp.degree,
    Finsupp.prod]
  ring

theorem symbol_homogeneous {P : MvPolynomial (Fin n) ℂ} (h : P.IsHomogeneous m) (w : ℕ → ℝ) :
    degreeSymbol w P = C (w m : ℂ) * P := by
  conv => rhs; arg 2; rw [P.as_sum]
  rw [degreeSymbol,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : a.degree = m := by
    by_contra hn
    exact (mem_support_iff.mp ha) (h.coeff_eq_zero hn)
  rw [he,C_mul_monomial]

theorem symbol_pair (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (w : ℕ → ℝ) :
    (∫ y, powerDual κ (eval y P) * eval y (degreeSymbol w P) ∂bergmanLaw n p).re =
      ∑ a ∈ P.support, w a.degree * dualCoeff p κ P a := by
  refine Eq.trans (show _ = ∫ y, (powerDual κ (eval y P) * eval y (degreeSymbol w P)).re ∂bergmanLaw n p from
    (integral_re (dual_eval_integrable hp hk P.continuous_eval (degreeSymbol w P).continuous_eval)).symm) ?_
  let F := fun (a : Fin n →₀ ℕ) (y : Fin n → ℂ) =>
    (powerDual κ (eval y P) * eval y (monomial a (coeff a P))).re
  have hi (a) : Integrable (F a) (bergmanLaw n p) :=
    (dual_eval_integrable hp hk P.continuous_eval (monomial a (coeff a P)).continuous_eval).re
  calc
    _ = ∫ y, ∑ a ∈ P.support, w a.degree * F a y ∂bergmanLaw n p := by
      apply integral_congr_ae
      filter_upwards with y
      rw [symbol_eval,Finset.mul_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm,Complex.re_ofReal_mul]
    _ = _ := by
      rw [integral_finset_sum _ (fun a _ => (hi a).const_mul (w a.degree))]
      simp only [integral_const_mul,F,dualCoeff]

#print axioms symbol_radial
#print axioms symbol_homogeneous
#print axioms symbol_pair
end Helson

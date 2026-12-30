import Pair62
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n m : ℕ} {p κ : ℝ}

def multiSymbol62 (w : (Fin n →₀ ℕ) → ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∑ a ∈ P.support, monomial a ((w a : ℂ) * coeff a P)

theorem multi_eval62 (w : (Fin n →₀ ℕ) → ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    eval y (multiSymbol62 w P) =
      ∑ a ∈ P.support, (w a : ℂ) * eval y (monomial a (coeff a P)) := by
  rw [multiSymbol62,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,eval_monomial,mul_assoc]

theorem multi_pair62 (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (w : (Fin n →₀ ℕ) → ℝ) :
    (∫ y, powerDual κ (eval y P) * eval y (multiSymbol62 w P) ∂bergmanLaw n p).re =
      ∑ a ∈ P.support, w a * dualCoeff p κ P a := by
  refine Eq.trans (show _ = ∫ y, (powerDual κ (eval y P) * eval y (multiSymbol62 w P)).re ∂bergmanLaw n p from
    (integral_re (dual_eval_integrable hp hk P.continuous_eval (multiSymbol62 w P).continuous_eval)).symm) ?_
  let F := fun (a : Fin n →₀ ℕ) (y : Fin n → ℂ) =>
    (powerDual κ (eval y P) * eval y (monomial a (coeff a P))).re
  have hi (a) : Integrable (F a) (bergmanLaw n p) :=
    (dual_eval_integrable hp hk P.continuous_eval (monomial a (coeff a P)).continuous_eval).re
  calc
    _ = ∫ y, ∑ a ∈ P.support, w a * F a y ∂bergmanLaw n p := by
      apply integral_congr_ae
      filter_upwards with y
      rw [multi_eval62,Finset.mul_sum,Complex.re_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_left_comm,Complex.re_ofReal_mul]
    _ = _ := by
      rw [integral_finset_sum _ (fun a _ => (hi a).const_mul (w a))]
      simp only [integral_const_mul,F,dualCoeff]

theorem multi_extend62 (w : (Fin n →₀ ℕ) → ℝ) (P : MvPolynomial (Fin n) ℂ)
    {T : Finset (Fin n →₀ ℕ)} (h : P.support ⊆ T) :
    multiSymbol62 w P = ∑ a ∈ T, monomial a ((w a : ℂ) * coeff a P) := by
  apply Finset.sum_subset h
  intro a _ ha
  rw [MvPolynomial.mem_support_iff,not_not] at ha
  simp [ha]

theorem multi_add62 (w : (Fin n →₀ ℕ) → ℝ) (P Q : MvPolynomial (Fin n) ℂ) :
    multiSymbol62 w (P+Q) = multiSymbol62 w P + multiSymbol62 w Q := by
  rw [multi_extend62 w (P+Q) MvPolynomial.support_add,
    multi_extend62 w P (show P.support ⊆ P.support ∪ Q.support from Finset.subset_union_left),
    multi_extend62 w Q (show Q.support ⊆ P.support ∪ Q.support from Finset.subset_union_right),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_add,mul_add,map_add]

theorem log_add62 (P Q : MvPolynomial (Fin n) ℂ) :
    logMultiplier (P+Q) = logMultiplier P + logMultiplier Q :=
  multi_add62 (fun a => Real.log (1+a.degree)) P Q

theorem log_sum62 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℂ) :
    logMultiplier (∑ i ∈ s, f i) = ∑ i ∈ s, logMultiplier (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [logMultiplier,degreeSymbol]
  | @insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,log_add62,ih]

#print axioms multi_pair62
#print axioms log_sum62
end Helson

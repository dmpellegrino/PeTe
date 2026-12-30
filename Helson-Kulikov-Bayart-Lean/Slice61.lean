import Average60
noncomputable section
namespace Helson
open MvPolynomial
variable {n m : ℕ}

def maskPoly61 (S : Finset (Fin n)) (x : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :=
  aeval (fun i => if i ∈ S then C (x i) else (X i : MvPolynomial (Fin n) ℂ)) P

theorem mask_eval61 (S : Finset (Fin n)) (x y : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    eval y (maskPoly61 S x P) = eval (fun i => if i ∈ S then x i else y i) P := by
  unfold maskPoly61
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add]
  | mul_X P i hP =>
    rw [map_mul,map_mul,hP,map_mul,aeval_X,eval_X]
    by_cases h : i ∈ S <;> simp [h]

theorem homogeneous_eval61 {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m)
    (a : ℂ) (x : Fin n → ℂ) :
    eval (fun i => a*x i) P = a^m * eval x P := by
  rw [eval_eq _ P,eval_eq x P,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have he : b.degree = m := by
    by_contra h
    exact (mem_support_iff.mp hb) (hm.coeff_eq_zero h)
  rw [← he]
  simp only [mul_pow,Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,Finsupp.degree,
    Finsupp.prod]
  ring

theorem mask_orbit61 {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m)
    (S : Finset (Fin n)) (x y : Fin n → ℂ) (t : ℝ) :
    eval (orbit t y) (maskPoly61 S x P) =
      Complex.exp (t*Complex.I)^m * eval y (maskPoly61 S (orbit (-t) x) P) := by
  rw [mask_eval61,mask_eval61,← homogeneous_eval61 hm]
  apply congrArg (fun u : Fin n → ℂ => eval u P)
  funext i
  by_cases hi : i ∈ S
  · simp only [hi,if_true,orbit,spin,Complex.ofReal_neg,neg_mul,← mul_assoc,
      ← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  · simp [hi,orbit,spin]

theorem mask_density61 {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m)
    (κ : ℝ) (S : Finset (Fin n)) (x y : Fin n → ℂ) (t : ℝ) :
    polynomialDensity κ (maskPoly61 S x P) (orbit t y) =
      polynomialDensity κ (maskPoly61 S (orbit (-t) x) P) y := by
  rw [polynomialDensity,polynomialDensity,mask_orbit61 hm,norm_mul,norm_pow,
    Complex.norm_exp_ofReal_mul_I,one_pow,one_mul]

theorem mask_compl61 (κ : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) (x y : Fin n → ℂ) :
    polynomialDensity κ (maskPoly61 S x P) y =
      polynomialDensity κ (maskPoly61 Sᶜ y P) x := by
  simp only [polynomialDensity,mask_eval61,Finset.mem_compl,ite_not]

theorem mask_density_compl61 {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m)
    (κ : ℝ) (S : Finset (Fin n)) (x y : Fin n → ℂ) (t : ℝ) :
    polynomialDensity κ (maskPoly61 S x P) (orbit t y) =
      polynomialDensity κ (maskPoly61 Sᶜ y P) (orbit (-t) x) :=
  (mask_density61 hm κ S x y t).trans (mask_compl61 κ P S _ _)

#print axioms mask_eval61
#print axioms mask_orbit61
#print axioms mask_density_compl61
end Helson

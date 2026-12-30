import PolynomialData

noncomputable section
namespace Helson

theorem exists_slice {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (y : Fin n → ℂ) :
    ∃ Q : Polynomial ℂ, ∀ x : ℂ, MvPolynomial.eval (Function.update y j x) P = Q.eval x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Polynomial.C a, fun x => by simp⟩
  | add P R hP hR =>
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨S,hS⟩ := hR
    refine ⟨Q + S, fun x => ?_⟩
    rw [map_add, hQ, hS, Polynomial.eval_add]
  | mul_X P i hP =>
    obtain ⟨Q,hQ⟩ := hP
    by_cases h : i = j
    · subst i
      refine ⟨Q * Polynomial.X, fun x => ?_⟩
      rw [map_mul, hQ, MvPolynomial.eval_X, Function.update_self,
        Polynomial.eval_mul, Polynomial.eval_X]
    · refine ⟨Q * Polynomial.C (y i), fun x => ?_⟩
      rw [map_mul, hQ, MvPolynomial.eval_X, Function.update_of_ne h,
        Polynomial.eval_mul, Polynomial.eval_C]

#print axioms exists_slice
end Helson

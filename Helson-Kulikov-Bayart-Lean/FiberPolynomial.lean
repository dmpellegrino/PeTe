import PolynomialData

noncomputable section
namespace Helson
open MvPolynomial

theorem exists_fiber {n : ℕ} (P : MvPolynomial (Fin (n+1)) ℂ) (z : ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ y : Fin n → ℂ,
      eval (Fin.cons z y : Fin (n+1) → ℂ) P = eval y Q := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C a, fun y => by simp⟩
  | add P R hP hR =>
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨S,hS⟩ := hR
    refine ⟨Q + S, fun y => ?_⟩
    rw [map_add, hQ, hS, map_add]
  | mul_X P i hP =>
    obtain ⟨Q,hQ⟩ := hP
    cases i using Fin.cases with
    | zero =>
      refine ⟨Q * C z, fun y => ?_⟩
      rw [map_mul, hQ, eval_X, Fin.cons_zero, map_mul, eval_C]
    | succ i =>
      refine ⟨Q * X i, fun y => ?_⟩
      rw [map_mul, hQ, eval_X, Fin.cons_succ, map_mul, eval_X]

theorem normalized_fiber {n : ℕ} {κ : ℝ} (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ) (z : ℂ) {a : ℝ} (ha : 0 < a) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ y : Fin n → ℂ,
      polynomialDensity κ P (Fin.cons z y) = a * polynomialDensity κ Q y := by
  obtain ⟨R,hR⟩ := exists_fiber P z
  refine ⟨C ((a⁻¹ ^ κ⁻¹ : ℝ) : ℂ) * R, fun y => ?_⟩
  have hi : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  unfold polynomialDensity
  rw [hR, map_mul, eval_C, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hi _), Real.mul_rpow (Real.rpow_nonneg hi _) (norm_nonneg _),
    Real.rpow_inv_rpow hi (by linarith : κ ≠ 0), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

theorem density_cont_fiber {n : ℕ} {κ : ℝ} (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ) (z : ℂ) :
    Continuous (fun y : Fin n → ℂ => polynomialDensity κ P (Fin.cons z y)) := by
  obtain ⟨Q,hQ⟩ := exists_fiber P z
  unfold polynomialDensity
  simp_rw [hQ]
  exact polynomial_cont hk Q

#print axioms exists_fiber
#print axioms normalized_fiber
#print axioms density_cont_fiber
end Helson

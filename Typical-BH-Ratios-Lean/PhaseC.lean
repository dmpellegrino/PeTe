import TorusC
namespace TypicalBH
open Torus Radial
noncomputable def phaseC {m n : ℕ} (x : Fin n → ℝ) (i : ↥(full m n)) : ℂ :=
  Complex.exp (↑(∑ j, ((i.val j:ℝ)-(m:ℝ)/n)*x j) * Complex.I)

theorem phasePoly {m n : ℕ} (x : Fin n → ℝ) (a : Coeff (full m n)) :
    ‖∑ i, a i * phaseC x i‖ = ‖poly (full m n) (coeffs a) (fun j => Circle.exp (x j))‖ := by
  let c := Circle.exp (-(∑ j, (m:ℝ)/n*x j))
  have he : ∑ i, a i * phaseC x i =
      poly (full m n) (coeffs a) (fun j => Circle.exp (x j)) * (c:ℂ) := by
    unfold poly
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc]
    apply congrArg (fun z : ℂ => a i * z)
    simp only [phaseC, sub_mul, Finset.sum_sub_distrib]
    simp only [sub_eq_add_neg, Complex.ofReal_add,
      add_mul, Complex.exp_add, c, Circle.coe_exp]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
  rw [he, norm_mul, Circle.norm_coe, mul_one]

theorem phaseSnoc {m n : ℕ} (x : Fin n → ℝ) (a : Coeff (full m (n+1))) :
    ‖∑ i, a i * phaseC (Fin.snoc (α := fun _ => ℝ) x 0) i‖ =
      ‖poly (full m (n+1)) (coeffs a) (Fin.snoc (α := fun _ => Circle)
        (fun j => Circle.exp (x j)) 1)‖ := by
  rw [phasePoly]
  have he : (fun j => Circle.exp (Fin.snoc (α := fun _ => ℝ) x 0 j)) =
      Fin.snoc (α := fun _ => Circle) (fun j => Circle.exp (x j)) 1 := by
    funext j
    cases j using Fin.lastCases with
    | last => simp
    | cast i => simp
  rw [he]
#print axioms phasePoly
#print axioms phaseSnoc
end TypicalBH


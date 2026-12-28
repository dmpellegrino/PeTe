import RosWeightedRowMarginal
open Finset
namespace RosWeighted
noncomputable section

theorem phase_projection_mean (z : ℂ) :
    ∑ q : Fin 4, (phaseScalar q*z).re = 0 := by
  rw [Fin.sum_univ_four]
  simp [phaseScalar,Complex.mul_re] <;> ring

theorem phase_projection_square (z : ℂ) :
    (∑ q : Fin 4, ((phaseScalar q*z).re)^2)/4 = ‖z‖^2/2 := by
  rw [Fin.sum_univ_four,Complex.sq_norm,Complex.normSq_apply]
  simp [phaseScalar,Complex.mul_re] <;> ring

theorem phase_projection_cross (z : ℂ) :
    ∑ q : Fin 4, (phaseScalar q*z).re*(phaseScalar q*z).im = 0 := by
  rw [Fin.sum_univ_four]
  simp [phaseScalar,Complex.mul_re,Complex.mul_im]
  ring

theorem phase_projection_im_square (z : ℂ) :
    (∑ q : Fin 4, ((phaseScalar q*z).im)^2)/4 = ‖z‖^2/2 := by
  rw [Fin.sum_univ_four,Complex.sq_norm,Complex.normSq_apply]
  simp [phaseScalar,Complex.mul_im]
  ring

theorem real_phase_mean (z : ℝ) : ∑ q : Fin 2, realSign q*z = 0 := by
  rw [Fin.sum_univ_two]
  simp [realSign]

theorem real_phase_square (z : ℝ) : (∑ q : Fin 2, (realSign q*z)^2)/2 = z^2 := by
  rw [Fin.sum_univ_two]
  simp [realSign] <;> ring

variable {X : Type} [Fintype X] [Nonempty X]

theorem complex_projection_mean (v : X → ℂ) (u : ℂ) :
    (∑ a : X × Fin 4, (phaseScalar a.2*(u*v a.1)).re)/
      (Fintype.card (X × Fin 4):ℝ) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [phase_projection_mean]
  simp

theorem complex_projection_variance (v : X → ℂ) (u : ℂ) :
    (∑ a : X × Fin 4, ((phaseScalar a.2*(u*v a.1)).re)^2)/
      (Fintype.card (X × Fin 4):ℝ) =
      ‖u‖^2/2*((∑ x, ‖v x‖^2)/(Fintype.card X:ℝ)) := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,Nat.cast_ofNat]
  rw [mul_comm (Fintype.card X:ℝ), div_mul_eq_div_div,sum_div]
  simp_rw [phase_projection_square,norm_mul,mul_pow,show ∀ a b : ℝ, a*b/2 = (a/2)*b by intros; ring]
  rw [← mul_sum]
  ring

theorem real_projection_mean (v : X → ℝ) (u : ℝ) :
    (∑ a : X × Fin 2, realSign a.2*(u*v a.1))/(Fintype.card (X × Fin 2):ℝ) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [real_phase_mean]
  simp

theorem real_projection_variance (v : X → ℝ) (u : ℝ) :
    (∑ a : X × Fin 2, (realSign a.2*(u*v a.1))^2)/(Fintype.card (X × Fin 2):ℝ) =
      u^2*((∑ x, (v x)^2)/(Fintype.card X:ℝ)) := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,Nat.cast_ofNat]
  rw [mul_comm (Fintype.card X:ℝ),div_mul_eq_div_div,sum_div]
  simp_rw [real_phase_square,mul_pow]
  rw [← mul_sum]
  ring

#print axioms complex_projection_variance
#print axioms real_projection_variance
#print axioms phase_projection_cross
end
end RosWeighted

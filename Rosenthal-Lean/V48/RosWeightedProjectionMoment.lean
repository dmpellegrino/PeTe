import RosWeightedGaussianGeneral
open Finset
namespace RosWeighted
noncomputable section

theorem finiteMean_prod_const {X Q : Type} [Fintype X] [Fintype Q] [Nonempty X] [Nonempty Q]
    (f : X → ℝ) : finiteMean (fun a : X × Q => f a.1) = finiteMean f := by
  unfold finiteMean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp only [sum_const,nsmul_eq_mul,card_univ,← mul_sum]
  have hQ : (Fintype.card Q:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm (Fintype.card X:ℝ),mul_div_mul_left _ _ hQ]

theorem finiteMean_mono {A : Type} [Fintype A] (f g : A → ℝ) (h : ∀ x, f x ≤ g x) :
    finiteMean f ≤ finiteMean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem finiteMean_mul {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    finiteMean (fun x => c*f x) = c*finiteMean f := by
  unfold finiteMean
  rw [← mul_sum,mul_div_assoc]

variable {X : Type} [Fintype X] [Nonempty X]

theorem complex_projection_pmoment (v : X → ℂ) (u : ℂ) (p : ℝ) (hp : 0 ≤ p) :
    finiteMean (fun a : X × Fin 4 => |(phaseScalar a.2*(u*v a.1)).re|^p) ≤
      ‖u‖^p*finiteMean (fun x => ‖v x‖^p) := by
  calc
    _ ≤ finiteMean (fun a : X × Fin 4 => ‖u‖^p*‖v a.1‖^p) := by
      apply finiteMean_mono
      intro a
      have hh := Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm
        (phaseScalar a.2*(u*v a.1))) hp
      simpa [norm_mul,phaseScalar_norm,Real.mul_rpow (norm_nonneg u) (norm_nonneg (v a.1))] using hh
    _ = _ := by rw [finiteMean_mul,finiteMean_prod_const (Q := Fin 4) (fun x => ‖v x‖^p)]

theorem real_projection_pmoment (v : X → ℝ) (u : ℝ) (p : ℝ) (hp : 0 ≤ p) :
    finiteMean (fun a : X × Fin 2 => |realSign a.2*(u*v a.1)|^p) ≤
      |u|^p*finiteMean (fun x => |v x|^p) := by
  have hs (q : Fin 2) : |realSign q| = 1 := by fin_cases q <;> simp [realSign]
  simp_rw [abs_mul,hs,one_mul,Real.mul_rpow (abs_nonneg u) (abs_nonneg _)]
  rw [finiteMean_mul,finiteMean_prod_const (Q := Fin 2) (fun x => |v x|^p)]

#print axioms complex_projection_pmoment
#print axioms real_projection_pmoment
end
end RosWeighted

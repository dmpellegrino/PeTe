import Full
import Ratios

namespace TypicalBH
open Torus Real

theorem angleBox (z : Circle) : ∃ θ : Set.Icc (0:ℝ) (2*π), Circle.exp θ.val = z := by
  have ha := Complex.neg_pi_lt_arg z.val
  have hb := Complex.arg_le_pi z.val
  by_cases hc : 0 ≤ z.val.arg
  · exact ⟨⟨z.val.arg, hc, by linarith [pi_pos]⟩, Circle.exp_arg z⟩
  · exact ⟨⟨z.val.arg + 2*π, by linarith [pi_pos], by linarith⟩,
      (Circle.periodic_exp _).trans (Circle.exp_arg z)⟩

theorem rotateFull (m n : ℕ) (a : ↥(full m n) → ℂ) (z : T n) (c : Circle) :
    poly (full m n) a (fun j => z j * c) =
      poly (full m n) a z * (c : ℂ)^m := by
  unfold poly
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Circle.coe_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    mem_full.mp i.property, mul_assoc]

theorem fullAngularSup (m n : ℕ) (a : ↥(full m (n+1)) → ℂ) :
    (⨆ z : T (n+1), ‖poly (full m (n+1)) a z‖) =
    ⨆ θ : Fin n → Set.Icc (0:ℝ) (2*π),
      ‖poly (full m (n+1)) a (Fin.snoc (α := fun _ => Circle)
        (fun j => Circle.exp (θ j).val) 1)‖ := by
  unfold iSup
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    let c := (z (Fin.last n))⁻¹
    choose θ hθ using fun j : Fin n => angleBox (z j.castSucc * c)
    refine ⟨θ, ?_⟩
    have he : Fin.snoc (α := fun _ => Circle) (fun j => Circle.exp (θ j).val) 1 =
        (fun j => z j * c) := by
      funext j
      cases j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; simp [c]
      | cast j => rw [Fin.snoc_castSucc]; exact hθ j
    dsimp only
    rw [he, rotateFull, norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one]
  · rintro _ ⟨θ, rfl⟩
    exact ⟨_, rfl⟩

#print axioms angleBox
#print axioms rotateFull
#print axioms fullAngularSup
end TypicalBH


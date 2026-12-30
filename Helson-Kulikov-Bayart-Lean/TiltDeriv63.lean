import Averaged62
noncomputable section
namespace Helson
open Real Finset
variable {n : ℕ}

theorem tilt_deriv63 {b p : ℝ} (hb : 1 < b) (hp : 1 < p)
    (y : Fin n → ℂ) (hy : ∀ j, ‖y j‖ < 1) :
    HasDerivAt (fun t : ℝ => ∏ j, ((t-1)/(b-1) * (1-‖y j‖^2)^(t-b)))
      ((∏ j, ((p-1)/(b-1) * (1-‖y j‖^2)^(p-b))) *
        (n/(p-1) + Real.log (∏ j, diskV p (y j))/p)) p := by
  let a := fun j => 1-‖y j‖^2
  let F := fun j (t : ℝ) => (t-1)/(b-1) * (a j)^(t-b)
  let D := fun j => 1/(p-1) + Real.log (a j)
  have ha (j) : 0 < a j := by unfold a; nlinarith [hy j,norm_nonneg (y j)]
  have hb' := (sub_pos.mpr hb).ne'
  have hp' := (sub_pos.mpr hp).ne'
  have hp0 : p ≠ 0 := by linarith
  have hf (j) : HasDerivAt (F j) (F j p * D j) p := by
    have hs : HasDerivAt (fun t => (t-1)/(b-1)) (1/(b-1)) p :=
      ((hasDerivAt_id' p).sub_const (1:ℝ)).div_const _
    have ht := (hasDerivAt_const p (a j)).rpow ((hasDerivAt_id' p).sub_const b) (ha j)
    convert hs.mul ht using 1
    unfold F D
    simp only [zero_mul,zero_add,one_mul]
    field_simp
    ring
  have hd : (∑ j, D j) = n/(p-1) + Real.log (∏ j, diskV p (y j))/p := by
    rw [Real.log_prod _ _ (fun j _ => (diskV_pos p (hy j)).ne')]
    unfold D
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_div]
    congr 1
    · ring
    · apply sum_congr rfl
      intro j _
      rw [diskV,Real.log_rpow (ha j),mul_div_cancel_left₀ _ hp0]
  change HasDerivAt (fun t => ∏ j, F j t) ((∏ j, F j p)*_) p
  rw [← hd,Finset.mul_sum]
  convert HasDerivAt.finset_prod (u := univ) (f := F)
    (f' := fun j => F j p * D j) (fun j _ => hf j) using 1
  apply sum_congr rfl
  intro j hj
  rw [smul_eq_mul,← mul_assoc,prod_erase_mul _ _ hj]

#print axioms tilt_deriv63
end Helson

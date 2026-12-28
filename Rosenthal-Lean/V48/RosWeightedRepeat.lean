import RosWeightedDyadic
open Finset
namespace RosWeighted
noncomputable section

/-- Scaling each of L copies by L^{-1/2} preserves total second moment. -/
theorem repeat_second {L V : ℝ} (hL : 0 < L) :
    L*((L^(-(1/2:ℝ)))^2*V) = V := by
  rw [← Real.rpow_two, ← Real.rpow_mul hL.le,
    show -(1/2:ℝ)*2 = -1 by norm_num, Real.rpow_neg hL.le, Real.rpow_one]
  field_simp [hL.ne']

/-- The p-th moment is multiplied by L^{1-p/2}. -/
theorem repeat_p {p L P : ℝ} (hL : 0 < L) :
    L*((L^(-(1/2:ℝ)))^p*P) = L^(1-p/2)*P := by
  rw [← Real.rpow_mul hL.le, show -(1/2:ℝ)*p = - (p/2) by ring]
  rw [show 1-p/2 = -(p/2)+1 by ring, Real.rpow_add_one hL.ne']
  ring

/-- A repeated list multiplies its combinatorial budget by the number of copies. -/
theorem repeat_budget {J L : ℕ} (b : Fin J → ℝ) :
    (∑ i : Fin L × Fin J, b i.2) = (L:ℝ)*∑ j, b j := by
  rw [Fintype.sum_prod_type]
  simp [sum_const, nsmul_eq_mul]

/-- Increasing the number of repetitions can make the p-moment as small
as desired, uniformly for a unit ball with a fixed initial moment bound. -/
theorem choose_repetition {p C c : ℝ} (hp : 2 < p) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ L : ℕ, 0 < L ∧ (L:ℝ)^(1-p/2)*C ≤ c := by
  have hr : 0 < p/2-1 := by linarith
  let x := ((C/c)^(1/(p/2-1)))+1
  obtain ⟨L,hL⟩ := exists_nat_gt x
  have hx : 1 ≤ x := by unfold x; exact le_add_of_nonneg_left (Real.rpow_nonneg (div_nonneg hC hc.le) _)
  have hLpos : 0 < L := by exact_mod_cast (show (0:ℝ) < L by linarith)
  refine ⟨L,hLpos,?_⟩
  have hpow : C/c ≤ (L:ℝ)^(p/2-1) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hC hc.le) _)
      (show (C/c)^(1/(p/2-1)) ≤ (L:ℝ) by unfold x at hL; linarith) hr.le
    rw [← Real.rpow_mul (div_nonneg hC hc.le), show 1/(p/2-1)*(p/2-1)=1 by rw [one_div, inv_mul_cancel₀ hr.ne'], Real.rpow_one] at h
    exact h
  have hLr : 0 < (L:ℝ)^(p/2-1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hLpos) _
  rw [show 1-p/2 = -(p/2-1) by ring, Real.rpow_neg (Nat.cast_nonneg L), ← div_eq_inv_mul]
  apply (div_le_iff₀ hLr).2
  exact (div_le_iff₀ hc).mp hpow |>.trans_eq (mul_comm _ _)

#print axioms repeat_second
#print axioms repeat_p
#print axioms repeat_budget
#print axioms choose_repetition
end
end RosWeighted

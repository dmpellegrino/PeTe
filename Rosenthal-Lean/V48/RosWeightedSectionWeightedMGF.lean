import RosWeightedSectionRefinedMGF
open Finset
namespace RosWeighted
noncomputable section
theorem section_square_refined_mgf :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1/16 →
      ∀ (k : ℕ) (u : Fin k → ℝ), (∑ i,u i^2 = 1) →
      finiteMean (fun ε => Real.exp (t*(RosKh.S u ε)^2)) ≤ Real.exp (t+C*t^2) ∧
      finiteMean (fun ε => Real.exp (-t*(RosKh.S u ε)^2)) ≤ Real.exp (-t+C*t^2) := by
  obtain ⟨D,hD,hd⟩ := frame_polynomial_exp_square 4 (by norm_num)
  obtain ⟨E,hE,he⟩ := section_refined_lower_mgf 2 (by norm_num)
  let C := 2*D+E
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro t ht ht1 k u hu
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hvar := frame_sign_variance u
  rw [hu] at hvar
  have hpoint (ε : Fin k → Bool) :
      Real.exp (t*(RosKh.S u ε)^2) ≤
        1+t*(RosKh.S u ε)^2+t^2*D*Real.exp ((RosKh.S u ε)^2/8) := by
    let z := RosKh.S u ε
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht1 (sq_nonneg z))
    have hExp' : Real.exp (t*z^2) ≤ Real.exp (z^2/16) := hExp.trans_eq (by congr 1; ring)
    have hp : z^4 ≤ D*Real.exp (z^2/16) := by
      have hh := hd z
      rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ z^4)] at hh
      exact hh
    have hquad : z^4*Real.exp (t*z^2) ≤ D*Real.exp (z^2/8) := by
      calc
        _ ≤ z^4*Real.exp (z^2/16) := mul_le_mul_of_nonneg_left hExp' (by positivity)
        _ ≤ _ := (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq (by rw [mul_assoc,← Real.exp_add]; congr 2; ring)
    have h := section_exp_quadratic (t*z^2) (mul_nonneg ht (sq_nonneg z))
    nlinarith [mul_le_mul_of_nonneg_left hquad (sq_nonneg t)]
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun ε _ => hpoint ε)) hc.le
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one,
    add_div,add_div,div_self hc.ne',mul_div_assoc,mul_div_assoc] at hsum
  have hExp := frame_sign_exp_square u hu.le
  unfold finiteMean at hvar hExp ⊢
  have hUp := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ t^2*D)
  constructor
  · apply hsum.trans
    apply le_trans _ (Real.add_one_le_exp (t+C*t^2))
    dsimp [C]
    nlinarith [mul_nonneg hE.le (sq_nonneg t)]
  · have hLow := he t ht k u hu.le
    simp_rw [Real.rpow_two,sq_abs] at hLow
    rw [show finiteMean (fun ε => (RosKh.S u ε)^2) = 1 by simpa [finiteMean] using hvar] at hLow
    unfold finiteMean at hLow
    exact hLow.trans (Real.exp_le_exp.mpr (by dsimp [C]; nlinarith [mul_nonneg hD.le (sq_nonneg t)]))
#print axioms section_square_refined_mgf
end
end RosWeighted

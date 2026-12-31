import RosWeightedFrameUpperConcentration
import RosWeightedFrameSquareConcentration
open Finset
namespace RosWeighted
noncomputable section

theorem section_exp_quadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp x ≤ 1+x+x^2*Real.exp x := by
  have h := frame_exp_le_one_add_mul_exp x
  have h' := mul_le_mul_of_nonneg_left h hx
  nlinarith

theorem section_truncation_scale (p H t : ℝ) (hp : 2 < p) (hH : 0 < H)
    (ht : 0 ≤ t) (htH : t ≤ H^(2/p-1)/16) (z : ℝ) :
    t*min (|z|^p) H ≤ z^2/16 := by
  have hq : 0 < 2/p := by positivity
  have hq1 : 2/p ≤ 1 := (div_le_one (by linarith)).2 hp.le
  let y := min (|z|^p) H
  have hy0 : 0 ≤ y := le_min (Real.rpow_nonneg (abs_nonneg _) _) hH.le
  have hyH : y ≤ H := min_le_right _ _
  have hyy : y^(2/p) ≤ z^2 := by
    have h := Real.rpow_le_rpow hy0 (min_le_left (|z|^p) H) hq.le
    rw [← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ (by linarith : p ≠ 0),Real.rpow_two,sq_abs] at h
    exact h
  by_cases hy : y = 0
  · change t*y ≤ _
    rw [hy,mul_zero]; positivity
  · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    have hpow := Real.rpow_le_rpow_of_nonpos hypos hyH (show 2/p-1 ≤ 0 by linarith)
    have hmul := mul_le_mul_of_nonneg_right hpow hy0
    rw [← Real.rpow_add_one hy,show 2/p-1+1=2/p by ring] at hmul
    change t*y ≤ _
    have hh := mul_le_mul_of_nonneg_right htH hy0
    linarith [hmul,hyy]

/-- Quadratic remainder in the one-row truncated MGF, uniform in the vector
and the number of Rademacher coordinates. -/
theorem section_refined_upper_mgf (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H t : ℝ), 0 < H → 0 ≤ t → t ≤ H^(2/p-1)/16 →
      ∀ (k : ℕ) (u : Fin k → ℝ), (∑ i, u i^2 ≤ 1) →
      finiteMean (fun ε => Real.exp (t * min (|RosKh.S u ε|^p) H)) ≤
        Real.exp (t*finiteMean (fun ε => |RosKh.S u ε|^p) + C*t^2) := by
  obtain ⟨D,hD,hd⟩ := frame_polynomial_exp_square (2*p) (by linarith)
  refine ⟨2*D,by positivity,?_⟩
  intro H t hH ht htH k u hu
  have hterm (ε : Fin k → Bool) :
      Real.exp (t * min (|RosKh.S u ε|^p) H) ≤
        1+t*|RosKh.S u ε|^p+t^2*D*Real.exp ((RosKh.S u ε)^2/8) := by
    let z := RosKh.S u ε
    let y := min (|z|^p) H
    have hy : 0 ≤ y := le_min (Real.rpow_nonneg (abs_nonneg _) _) hH.le
    have hle : y ≤ |z|^p := min_le_left _ _
    have he := Real.exp_le_exp.mpr (section_truncation_scale p H t hp hH ht htH z)
    have hy2 : y^2 ≤ |z|^(2*p) := by
      have h' := pow_le_pow_left₀ hy hle 2
      rwa [← Real.rpow_two (|z|^p),← Real.rpow_mul (abs_nonneg _),mul_comm p 2] at h'
    have hquad : y^2*Real.exp (t*y) ≤ D*Real.exp (z^2/8) := by
      calc
        _ ≤ |z|^(2*p)*Real.exp (z^2/16) := mul_le_mul hy2 he (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ (D*Real.exp (z^2/16))*Real.exp (z^2/16) := mul_le_mul_of_nonneg_right (hd z) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    have hlin := mul_le_mul_of_nonneg_left hle ht
    have hbound := mul_le_mul_of_nonneg_left hquad (sq_nonneg t)
    have hh := section_exp_quadratic (t*y) (mul_nonneg ht hy)
    nlinarith
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun ε _ => hterm ε)) hc.le
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one,
    add_div,add_div,div_self hc.ne',mul_div_assoc,mul_div_assoc] at hsum
  have hExp := frame_sign_exp_square u hu
  unfold finiteMean at hExp ⊢
  have hh := mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ t^2*D)
  exact hsum.trans (by linarith [Real.add_one_le_exp (t*((∑ ε, |RosKh.S u ε|^p)/(Fintype.card (Fin k → Bool):ℝ))+2*D*t^2)])

theorem section_refined_lower_mgf (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ (k : ℕ) (u : Fin k → ℝ),
      (∑ i, u i^2 ≤ 1) →
      finiteMean (fun ε => Real.exp (-t*|RosKh.S u ε|^p)) ≤
        Real.exp (-t*finiteMean (fun ε => |RosKh.S u ε|^p) + C*t^2) := by
  obtain ⟨C,hC,hkh⟩ := RosKh.real (2*p) (by positivity)
  refine ⟨C,hC,?_⟩
  intro t ht k u hu
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hmoment := hkh k u
  have hpow : (∑ i, u i^2)^(2*p/2) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) hu (by positivity : 0 ≤ 2*p/2)
  have hmoment' := hmoment.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (Fintype.card (Fin k → Bool):ℝ)*C))
  rw [mul_one] at hmoment'
  have hm : (∑ ε, |RosKh.S u ε|^(2*p))/(Fintype.card (Fin k → Bool):ℝ) ≤ C := by
    apply (div_le_iff₀ hc).2
    simpa only [RosKh.S,RosKh.term,mul_comm] using hmoment'
  have hpoint (ε : Fin k → Bool) :
      Real.exp (-t*|RosKh.S u ε|^p) ≤ 1 - t*|RosKh.S u ε|^p + t^2*|RosKh.S u ε|^(2*p) := by
    have hh := frame_exp_neg_le_quadratic (t*|RosKh.S u ε|^p) (by positivity)
    rw [← neg_mul,mul_pow,← Real.rpow_two (|RosKh.S u ε|^p),← Real.rpow_mul (abs_nonneg _),mul_comm p 2] at hh
    exact hh
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun ε _ => hpoint ε)) hc.le
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one,
    add_div,sub_div,div_self hc.ne',mul_div_assoc,mul_div_assoc] at hsum
  unfold finiteMean
  have hh := mul_le_mul_of_nonneg_left hm (sq_nonneg t)
  exact hsum.trans (by linarith [Real.add_one_le_exp (-t*((∑ ε, |RosKh.S u ε|^p)/(Fintype.card (Fin k → Bool):ℝ))+C*t^2)])

#print axioms section_refined_upper_mgf
#print axioms section_refined_lower_mgf
end
end RosWeighted

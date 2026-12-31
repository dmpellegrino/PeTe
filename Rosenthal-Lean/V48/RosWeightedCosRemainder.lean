import RosWeightedPhaseCovariance
open Finset
namespace RosWeighted
noncomputable section

theorem cos_remainder_global (x : ℝ) :
    |Real.cos x-(1-x^2/2)| ≤ 3*x^2 := by
  by_cases hx : |x| ≤ 1
  · refine (Real.cos_bound hx).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h2 : |x|^2 ≤ 1 := by simpa using h
    rw [show |x|^4 = (|x|^2)^2 by ring]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg |x|)
    nlinarith [sq_abs x]
  · have hx' : 1 < |x| := lt_of_not_ge hx
    have hsq : 1 ≤ x^2 := by nlinarith [sq_abs x,abs_nonneg x]
    have h1 := abs_sub (Real.cos x) (1-x^2/2)
    have h2 := abs_sub (1:ℝ) (x^2/2)
    have h3 := Real.abs_cos_le_one x
    rw [abs_of_nonneg (by positivity : 0 ≤ x^2/2),abs_one] at h2
    linarith

theorem cos_remainder_split (p a x : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1) :
    |Real.cos x-(1-x^2/2)| ≤ a^2*x^2 + 3*a^(2-p)*|x|^p := by
  by_cases hx : |x| ≤ a
  · refine (Real.cos_bound (hx.trans ha1)).trans ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg x) hx 2
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg |x|)
    rw [show |x|^4 = (|x|^2)^2 by ring]
    have h3 : 0 ≤ 3*a^(2-p)*|x|^p := by positivity
    nlinarith [sq_abs x]
  · have hh := lindeberg_scalar p a |x| hp ha (abs_nonneg x)
    rw [if_pos (lt_of_not_ge hx),sq_abs] at hh
    exact (cos_remainder_global x).trans (by nlinarith [sq_nonneg a, sq_nonneg x])

variable {A : Type} [Fintype A] [Nonempty A]

def finiteMean (f : A → ℝ) : ℝ := (∑ x, f x)/(Fintype.card A:ℝ)

theorem finiteMean_cos_remainder (u : A → ℝ) (p a : ℝ)
    (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1) :
    |finiteMean (fun x => Real.cos (u x))-(1-finiteMean (fun x => (u x)^2)/2)| ≤
      a^2*finiteMean (fun x => (u x)^2)+3*a^(2-p)*finiteMean (fun x => |u x|^p) := by
  classical
  have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : finiteMean (fun x => Real.cos (u x))-(1-finiteMean (fun x => (u x)^2)/2) =
      finiteMean (fun x => Real.cos (u x)-(1-(u x)^2/2)) := by
    unfold finiteMean
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,← sum_div]
    field_simp
    ring
  rw [h1]
  unfold finiteMean
  rw [abs_div,abs_of_pos hA,← mul_div_assoc,← mul_div_assoc,← add_div, mul_sum,mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun x _ => cos_remainder_split p a (u x) hp ha ha1)) hA.le

#print axioms cos_remainder_split
#print axioms finiteMean_cos_remainder
end
end RosWeighted

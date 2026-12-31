import RosWeightedProductApprox
open Finset
namespace RosWeighted
noncomputable section
variable {A I : Type} [Fintype A] [Nonempty A] [Fintype I]

theorem finiteMean_variance_small (u : A → ℝ) (p a : ℝ) (hp : 2 < p) (ha : 0 < a) :
    finiteMean (fun x => (u x)^2) ≤ a^2+a^(2-p)*finiteMean (fun x => |u x|^p) := by
  classical
  have hA : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  unfold finiteMean
  have hpoint (x : A) : (u x)^2 ≤ a^2+a^(2-p)*|u x|^p := by
    by_cases hx : |u x| ≤ a
    · have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at h
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · have h := lindeberg_scalar p a |u x| hp ha (abs_nonneg _)
      rw [if_pos (lt_of_not_ge hx),sq_abs] at h
      exact h.trans (le_add_of_nonneg_left (sq_nonneg _))
  calc
    _ ≤ (∑ x : A, (a^2+a^(2-p)*|u x|^p))/(Fintype.card A:ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun x _ => hpoint x) hA.le
    _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,add_div,mul_div_assoc,mul_div_assoc]; field_simp

theorem gaussian_product_approx (u : I → A → ℝ) (p a : ℝ)
    (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (V P : ℝ)
    (hV : V = ∑ i, finiteMean (fun x => (u i x)^2))
    (hP : P = ∑ i, finiteMean (fun x => |u i x|^p)) (hV1 : V ≤ 1) :
    |(∏ i, finiteMean (fun x => Real.cos (u i x)))-Real.exp (-V/2)| ≤
      (5/4)*a^2+(13/4)*a^(2-p)*P := by
  classical
  let v := fun i => finiteMean (fun x => (u i x)^2)
  let m := fun i => finiteMean (fun x => |u i x|^p)
  have hv (i : I) : 0 ≤ v i := finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hm (i : I) : 0 ≤ m i := finiteMean_nonneg _ (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hvi (i : I) : v i ≤ V := by rw [hV]; exact single_le_sum (fun j _ => hv j) (mem_univ i)
  have hmi (i : I) : m i ≤ P := by rw [hP]; exact single_le_sum (fun j _ => hm j) (mem_univ i)
  have hP0 : 0 ≤ P := by rw [hP]; exact sum_nonneg fun i _ => hm i
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun i _ => hv i
  have hvs : ∑ i, (v i)^2 ≤ (a^2+a^(2-p)*P)*V := by
    rw [hV,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := (finiteMean_variance_small (u i) p a hp ha).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hmi i) (Real.rpow_nonneg ha.le _)) _)
    change v i ≤ a^2+a^(2-p)*P at h
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h (hv i)
  have hprod : Real.exp (-V/2) = ∏ i, Real.exp (-v i/2) := by
    rw [← Real.exp_sum,hV,← sum_neg_distrib,← sum_div]
  rw [hprod]
  refine (product_difference_bound univ _ _ (fun i _ => finiteMean_cos_abs_le_one _)
    (fun i _ => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by linarith [hv i]))).trans ?_
  calc
    _ ≤ ∑ i, (a^2*v i+3*a^(2-p)*m i+(v i)^2/4) :=
      sum_le_sum fun i _ => finiteMean_cos_gauss (u i) p a hp ha ha1 (by linarith [hvi i])
    _ = a^2*V+3*a^(2-p)*P+(∑ i, (v i)^2)/4 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div,hV,hP]
    _ ≤ a^2*V+3*a^(2-p)*P+((a^2+a^(2-p)*P)*V)/4 := by linarith
    _ ≤ _ := by
      have h0 : 0 ≤ a^2+a^(2-p)*P := by positivity
      have h1 := mul_le_mul_of_nonneg_left hV1 h0
      have h2 := mul_le_mul_of_nonneg_left hV1 (sq_nonneg a)
      nlinarith

#print axioms gaussian_product_approx
end
end RosWeighted

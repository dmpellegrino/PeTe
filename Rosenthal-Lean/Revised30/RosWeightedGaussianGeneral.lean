import RosWeightedCharacteristic
open Finset
namespace RosWeighted
noncomputable section

theorem gaussian_factor_remainder_all (v : ℝ) (hv : 0 ≤ v) :
    |(1-v/2)-Real.exp (-v/2)| ≤ v^2/4 := by
  by_cases h : v ≤ 2
  · exact gaussian_factor_remainder v hv h
  · have hv2 : 2 < v := lt_of_not_ge h
    rw [abs_of_nonpos (by linarith [Real.exp_pos (-v/2)])]
    have he := Real.exp_le_one_iff.mpr (show -v/2 ≤ 0 by linarith)
    nlinarith

theorem finiteMean_cos_gauss_all {A : Type} [Fintype A] [Nonempty A] (u : A → ℝ)
    (p a : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1) :
    |finiteMean (fun x => Real.cos (u x))-Real.exp (-finiteMean (fun x => (u x)^2)/2)| ≤
      a^2*finiteMean (fun x => (u x)^2)+3*a^(2-p)*finiteMean (fun x => |u x|^p)+
        (finiteMean (fun x => (u x)^2))^2/4 := by
  let v := finiteMean (fun x => (u x)^2)
  have hv0 : 0 ≤ v := finiteMean_nonneg _ (fun x => sq_nonneg _)
  exact (abs_sub_le _ (1-v/2) _).trans
    (add_le_add (finiteMean_cos_remainder u p a hp ha ha1) (gaussian_factor_remainder_all v hv0))

theorem gaussian_product_approx_all {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    (u : I → A → ℝ) (p a : ℝ)
    (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1) (V P : ℝ)
    (hV : V = ∑ i, finiteMean (fun x => (u i x)^2))
    (hP : P = ∑ i, finiteMean (fun x => |u i x|^p)) :
    |(∏ i, finiteMean (fun x => Real.cos (u i x)))-Real.exp (-V/2)| ≤
      (5/4)*a^2*V+(3+V/4)*a^(2-p)*P := by
  classical
  let v := fun i => finiteMean (fun x => (u i x)^2)
  let m := fun i => finiteMean (fun x => |u i x|^p)
  have hv (i : I) : 0 ≤ v i := finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hm (i : I) : 0 ≤ m i := finiteMean_nonneg _ (fun x => Real.rpow_nonneg (abs_nonneg _) _)
  have hmi (i : I) : m i ≤ P := by rw [hP]; exact single_le_sum (fun j _ => hm j) (mem_univ i)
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
      sum_le_sum fun i _ => finiteMean_cos_gauss_all (u i) p a hp ha ha1
    _ = a^2*V+3*a^(2-p)*P+(∑ i, (v i)^2)/4 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div,hV,hP]
    _ ≤ a^2*V+3*a^(2-p)*P+((a^2+a^(2-p)*P)*V)/4 := by linarith
    _ = _ := by ring

variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem row_characteristic_approx_all (s : X) (u : I → X × Q → ℝ)
    (τ : Equiv.Perm (X × Q)) (hτ : ∀ i x, u i (τ x) = -u i x)
    (p a V P : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (hV : V = ∑ i, finiteMean (fun x => (u i x)^2))
    (hP : P = ∑ i, finiteMean (fun x => |u i x|^p)) :
    ‖(∑ ω : RowSample I X Q, Complex.exp (((∑ i, u i (rowDraw s ω i)):ℝ)*Complex.I))/
      (Fintype.card (RowSample I X Q):ℂ) - (Real.exp (-V/2):ℂ)‖ ≤
      (5/4)*a^2*V+(3+V/4)*a^(2-p)*P := by
  rw [row_characteristic_product s u τ hτ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact gaussian_product_approx_all u p a hp ha ha1 V P hV hP

#print axioms gaussian_product_approx_all
#print axioms row_characteristic_approx_all
end
end RosWeighted

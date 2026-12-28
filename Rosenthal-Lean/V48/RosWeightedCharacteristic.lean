import RosWeightedGaussianProduct
open Finset
namespace RosWeighted
noncomputable section
variable {A : Type} [Fintype A]

theorem finite_exp_mean_re (u : A → ℝ) :
    ((∑ x : A, Complex.exp ((u x:ℂ)*Complex.I))/(Fintype.card A:ℂ)).re =
      finiteMean (fun x => Real.cos (u x)) := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re,finiteMean]

theorem finite_exp_mean_im (u : A → ℝ) :
    ((∑ x : A, Complex.exp ((u x:ℂ)*Complex.I))/(Fintype.card A:ℂ)).im =
      finiteMean (fun x => Real.sin (u x)) := by
  rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.im_sum]
  simp only [Complex.exp_ofReal_mul_I_im,finiteMean]

theorem finite_exp_mean_symmetric (u : A → ℝ) (τ : Equiv.Perm A) (hτ : ∀ x, u (τ x) = -u x) :
    (∑ x : A, Complex.exp ((u x:ℂ)*Complex.I))/(Fintype.card A:ℂ) =
      (finiteMean (fun x => Real.cos (u x)):ℂ) := by
  apply Complex.ext
  · rw [finite_exp_mean_re,Complex.ofReal_re]
  · rw [finite_exp_mean_im,Complex.ofReal_im]
    have h := Equiv.sum_comp τ (fun x => Real.sin (u x))
    simp_rw [hτ,Real.sin_neg,sum_neg_distrib] at h
    unfold finiteMean
    rw [show (∑ x, Real.sin (u x)) = 0 by linarith,zero_div]

variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem row_characteristic_product (s : X) (u : I → X × Q → ℝ)
    (τ : Equiv.Perm (X × Q)) (hτ : ∀ i x, u i (τ x) = -u i x) :
    (∑ ω : RowSample I X Q,
      Complex.exp (((∑ i, u i (rowDraw s ω i)):ℝ)*Complex.I))/
      (Fintype.card (RowSample I X Q):ℂ) =
      ((∏ i, finiteMean (fun x => Real.cos (u i x))):ℝ) := by
  classical
  have h := rowDraw_product s (fun i x => Complex.exp ((u i x:ℂ)*Complex.I))
  have he (ω : RowSample I X Q) :
      Complex.exp (((∑ i, u i (rowDraw s ω i)):ℝ)*Complex.I) =
        ∏ i, Complex.exp ((u i (rowDraw s ω i):ℂ)*Complex.I) := by
    rw [Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp only [← he] at h
  simp_rw [finite_exp_mean_symmetric (u _) τ (hτ _)] at h
  rw [Complex.ofReal_prod]
  exact h

theorem row_characteristic_approx (s : X) (u : I → X × Q → ℝ)
    (τ : Equiv.Perm (X × Q)) (hτ : ∀ i x, u i (τ x) = -u i x)
    (p a V P : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (hV : V = ∑ i, finiteMean (fun x => (u i x)^2))
    (hP : P = ∑ i, finiteMean (fun x => |u i x|^p)) (hV1 : V ≤ 1) :
    ‖(∑ ω : RowSample I X Q, Complex.exp (((∑ i, u i (rowDraw s ω i)):ℝ)*Complex.I))/
      (Fintype.card (RowSample I X Q):ℂ) - (Real.exp (-V/2):ℂ)‖ ≤
      (5/4)*a^2+(13/4)*a^(2-p)*P := by
  rw [row_characteristic_product s u τ hτ,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact gaussian_product_approx u p a hp ha ha1 V P hV hP hV1

#print axioms row_characteristic_product
#print axioms row_characteristic_approx
end
end RosWeighted

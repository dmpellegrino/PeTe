import RosWeightedFrameSquareMGF
open Finset
namespace RosWeighted
noncomputable section

theorem frame_exp_neg_le_quadratic (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2 := by
  rw [Real.exp_neg]
  have h1 : (Real.exp x)⁻¹ ≤ (1+x)⁻¹ := by rw [← one_div, ← one_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp x])
  refine h1.trans ?_
  rw [inv_eq_one_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+x)).2
  nlinarith [pow_nonneg hx 3]

theorem frame_sign_exp_negative_square {k : ℕ} (u : Fin k → ℝ)
    (hu : ∑ i, u i^2 = 1) :
    finiteMean (fun ε => Real.exp (-(RosKh.S u ε)^2/32)) ≤ Real.exp (-3/128) := by
  have hh := frame_sign_even_moment_sharp u hu.le 1
  have h4 : (∑ ε, RosKh.S u ε^4) ≤ (Fintype.card (Fin k → Bool):ℝ)*8 := by
    norm_num at hh ⊢
    linarith
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hv := frame_sign_variance u
  unfold finiteMean at hv
  rw [hu, div_eq_iff hc.ne',one_mul] at hv
  unfold finiteMean
  have hpoint (ε : Fin k → Bool) :
      Real.exp (-(RosKh.S u ε)^2/32) ≤ 1-(RosKh.S u ε)^2/32+(RosKh.S u ε)^4/1024 := by
    have h := frame_exp_neg_le_quadratic ((RosKh.S u ε)^2/32) (by positivity)
    rw [← neg_div] at h
    convert h using 1 <;> ring
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun ε _ => hpoint ε)) hc.le
  rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one,← sum_div,← sum_div,hv] at hsum
  refine hsum.trans ?_
  have h4' := div_le_div_of_nonneg_right h4 (by norm_num : 0 ≤ (1024:ℝ))
  apply le_trans (div_le_div_of_nonneg_right (add_le_add_left h4' _) hc.le)
  calc
    ((Fintype.card (Fin k → Bool):ℝ) - (Fintype.card (Fin k → Bool):ℝ)/32 + (Fintype.card (Fin k → Bool):ℝ)*8/1024)/(Fintype.card (Fin k → Bool):ℝ) = 1 + (-3/128) := by field_simp [hc.ne']; ring
    _ ≤ Real.exp (-3/128) := by linarith [Real.add_one_le_exp (-3/128)]

theorem frame_rademacher_square_upper {k L : ℕ} (hL : 0 < L) (u : Fin k → ℝ)
    (hu : ∑ i, u i^2 ≤ 1) :
    RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      4*(L:ℝ) ≤ ∑ s, RosKh.S u (ω s)^2) ≤ Real.exp (-(L:ℝ)/4) := by
  classical
  let f := fun a : Fin k → Bool => (RosKh.S u a)^2/8
  let F := fun ω : Fin L → (Fin k → Bool) => ∑ s, f (ω s)
  have hsingle : finiteMean (fun a => Real.exp (f a)) ≤ Real.exp (1/4) :=
    (frame_sign_exp_square_sharp u hu).trans (by linarith [Real.add_one_le_exp (1/4)])
  have hprod : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp ((L:ℝ)/4) := by
    rw [frame_product_mgf (fun _ : Fin L => f)]
    calc
      _ ≤ ∏ _ : Fin L, Real.exp (1/4) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · exact fun _ _ => hsingle
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; congr 1; ring
  have hmark := finite_exp_markov F ((L:ℝ)/2) ((L:ℝ)/4) hprod
  have he : (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      4*(L:ℝ) ≤ ∑ s, RosKh.S u (ω s)^2) =
      univ.filter fun ω => (L:ℝ)/2 ≤ F ω := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,F,f,← sum_div]
    constructor <;> intro hh <;> linarith
  rw [he]
  exact hmark.trans_eq (by congr 1; ring)

theorem frame_rademacher_square_lower {k L : ℕ} (hL : 0 < L) (u : Fin k → ℝ)
    (hu : ∑ i, u i^2 = 1) :
    RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (∑ s, RosKh.S u (ω s)^2) ≤ (L:ℝ)/4) ≤ Real.exp (-(L:ℝ)/64) := by
  classical
  let f := fun a : Fin k → Bool => -(RosKh.S u a)^2/32
  let F := fun ω : Fin L → (Fin k → Bool) => ∑ s, f (ω s)
  have hsingle : finiteMean (fun a => Real.exp (f a)) ≤ Real.exp (-3/128) :=
    frame_sign_exp_negative_square u hu
  have hprod : finiteMean (fun ω => Real.exp (F ω)) ≤ Real.exp (-(L:ℝ)*3/128) := by
    rw [frame_product_mgf (fun _ : Fin L => f)]
    calc
      _ ≤ ∏ _ : Fin L, Real.exp (-3/128) := by
        apply prod_le_prod
        · intro i hi; unfold finiteMean; positivity
        · exact fun _ _ => hsingle
      _ = _ := by rw [← Real.exp_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; congr 1; ring
  have hmark := finite_exp_markov F (-(L:ℝ)/128) (-(L:ℝ)*3/128) hprod
  have he : (univ.filter fun ω : Fin L → (Fin k → Bool) =>
      (∑ s, RosKh.S u (ω s)^2) ≤ (L:ℝ)/4) =
      univ.filter fun ω => -(L:ℝ)/128 ≤ F ω := by
    ext ω
    simp only [mem_filter,mem_univ,true_and,F,f,← sum_div,sum_neg_distrib]
    constructor <;> intro hh <;> linarith
  rw [he]
  exact hmark.trans_eq (by congr 1; ring)

#print axioms frame_rademacher_square_upper
#print axioms frame_rademacher_square_lower
end
end RosWeighted

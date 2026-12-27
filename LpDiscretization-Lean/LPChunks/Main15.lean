import Mathlib


namespace PTInterlace
open scoped BigOperators

/-- A pointwise three-factor estimate, using weighted AM-GM instead
of complex interpolation. The exponents correspond to a matrix entry,
an input coordinate and a dual output coordinate. -/
theorem interpolation_three_factor
    (e x y s a d alpha beta gamma : ℝ)
    (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hsum : alpha+beta+gamma=1)
    (hes : s*alpha+s*beta=1)
    (hxa : a*alpha+a*gamma=1)
    (hyd : d*beta+d*gamma=1) :
    e*x*y ≤ alpha*(e^s*x^a)+beta*(e^s*y^d)+gamma*(x^a*y^d) := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (p₁ := e^s*x^a) (p₂ := e^s*y^d) (p₃ := x^a*y^d) ha hb hg
    (mul_nonneg (Real.rpow_nonneg he s) (Real.rpow_nonneg hx a))
    (mul_nonneg (Real.rpow_nonneg he s) (Real.rpow_nonneg hy d))
    (mul_nonneg (Real.rpow_nonneg hx a) (Real.rpow_nonneg hy d)) hsum
  have hf : (e^s*x^a)^alpha*(e^s*y^d)^beta*(x^a*y^d)^gamma = e*x*y := by
    rw [Real.mul_rpow (Real.rpow_nonneg he s) (Real.rpow_nonneg hx a),
      Real.mul_rpow (Real.rpow_nonneg he s) (Real.rpow_nonneg hy d),
      Real.mul_rpow (Real.rpow_nonneg hx a) (Real.rpow_nonneg hy d)]
    simp only [← Real.rpow_mul he, ← Real.rpow_mul hx, ← Real.rpow_mul hy]
    calc
      _ = (e^(s*alpha)*e^(s*beta))*(x^(a*alpha)*x^(a*gamma))*
          (y^(d*beta)*y^(d*gamma)) := by ring
      _ = e^(s*alpha+s*beta)*x^(a*alpha+a*gamma)*y^(d*beta+d*gamma) := by
        have he0 : s*alpha+s*beta ≠ 0 := by rw [hes]; norm_num
        have hx0 : a*alpha+a*gamma ≠ 0 := by rw [hxa]; norm_num
        have hy0 : d*beta+d*gamma ≠ 0 := by rw [hyd]; norm_num
        rw [← Real.rpow_add' he he0, ← Real.rpow_add' hx hx0,
          ← Real.rpow_add' hy hy0]
      _ = _ := by rw [hes,hxa,hyd,Real.rpow_one,Real.rpow_one,Real.rpow_one]
  rw [hf] at h
  exact h

/-- Normalized bilinear interpolation estimate for a nonnegative
matrix with row and column s-power sums bounded by one. No
interpolation theorem is assumed. -/
theorem normalized_matrix_bilinear_interpolation
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ) (y : I → ℝ)
    (s a d alpha beta gamma : ℝ)
    (he : ∀ i j, 0 ≤ E i j) (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hg : 0 ≤ gamma)
    (hsum : alpha+beta+gamma=1)
    (hes : s*alpha+s*beta=1)
    (hxa : a*alpha+a*gamma=1)
    (hyd : d*beta+d*gamma=1)
    (hrow : ∀ i, (∑ j, E i j ^ s) ≤ 1)
    (hcol : ∀ j, (∑ i, E i j ^ s) ≤ 1)
    (hX : (∑ j, x j ^ a) ≤ 1)
    (hY : (∑ i, y i ^ d) ≤ 1) :
    (∑ i, ∑ j, E i j*x j*y i) ≤ 1 := by
  have h1 : (∑ i, ∑ j, E i j ^ s*x j ^ a) ≤ 1 := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, E i j ^ s)*x j ^ a := by
        simp only [Finset.sum_mul]
      _ ≤ ∑ j, 1*x j ^ a := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (Real.rpow_nonneg (hx j) _))
      _ ≤ 1 := by simpa only [one_mul] using hX
  have h2 : (∑ i, ∑ j, E i j ^ s*y i ^ d) ≤ 1 := by
    calc
      _ = ∑ i, (∑ j, E i j ^ s)*y i ^ d := by
        simp only [Finset.sum_mul]
      _ ≤ ∑ i, 1*y i ^ d := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hrow i) (Real.rpow_nonneg (hy i) _))
      _ ≤ 1 := by simpa only [one_mul] using hY
  have h3 : (∑ i, ∑ j, x j ^ a*y i ^ d) ≤ 1 := by
    calc
      _ = (∑ j, x j ^ a)*(∑ i, y i ^ d) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
      _ ≤ 1*1 := mul_le_mul hX hY
        (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hy i) _)) zero_le_one
      _ = 1 := one_mul _
  calc
    _ ≤ ∑ i, ∑ j, (alpha*(E i j ^ s*x j ^ a)+
        beta*(E i j ^ s*y i ^ d)+gamma*(x j ^ a*y i ^ d)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
        interpolation_three_factor (E i j) (x j) (y i) s a d alpha beta gamma
          (he i j) (hx j) (hy i) ha hb hg hsum hes hxa hyd))
    _ = alpha*(∑ i, ∑ j, E i j ^ s*x j ^ a)+
        beta*(∑ i, ∑ j, E i j ^ s*y i ^ d)+
        gamma*(∑ i, ∑ j, x j ^ a*y i ^ d) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ alpha*1+beta*1+gamma*1 :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 hb)) (mul_le_mul_of_nonneg_left h3 hg)
    _ = 1 := by simpa only [mul_one] using hsum

/-- The exponents used by the finite matrix inequality. This covers
the interior range 1<a<Q needed for the cross-projection argument. -/
theorem interpolation_weight_relations
    (Q a : ℝ) (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q) :
    let s := Q/(Q-1)
    let alpha := 1/a-1/Q
    let beta := 1-1/a
    let gamma := 1/Q
    let d := 1/(1-alpha)
    0 < alpha ∧ 0 ≤ beta ∧ 0 ≤ gamma ∧
      alpha+beta+gamma=1 ∧
      s*alpha+s*beta=1 ∧ a*alpha+a*gamma=1 ∧
      d*beta+d*gamma=1 := by
  dsimp only
  have hQ0 : 0 < Q := by linarith
  have ha0 : 0 < a := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hp : 0 < 1/a-1/Q := by
    apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt ha0 haQ
  have hb : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_one ha0).2 ha.le)
  have hg : 0 < 1/Q := one_div_pos.mpr hQ0
  have hd : 0 < 1-(1/a-1/Q) := by linarith
  refine ⟨hp,hb,hg.le,by ring,?_,?_,?_⟩
  · field_simp [ne_of_gt hQ0,ne_of_gt ha0,ne_of_gt hQ1]; ring
  · field_simp [ne_of_gt hQ0,ne_of_gt ha0]; ring
  · have he : (1-1/a)+1/Q = 1-(1/a-1/Q) := by ring
    calc
      _ = (1/(1-(1/a-1/Q)))*((1-1/a)+1/Q) := by ring
      _ = 1 := by rw [he]; exact div_mul_cancel₀ 1 (ne_of_gt hd)

/-- The normalized interpolation bilinear inequality specialized to
the conjugate exponent and the reciprocal relation in the paper. -/
theorem interlace_normalized_matrix_interpolation
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ) (y : I → ℝ)
    (Q a : ℝ) (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q)
    (he : ∀ i j, 0 ≤ E i j) (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hrow : ∀ i, (∑ j, E i j ^ (Q/(Q-1))) ≤ 1)
    (hcol : ∀ j, (∑ i, E i j ^ (Q/(Q-1))) ≤ 1)
    (hX : (∑ j, x j ^ a) ≤ 1)
    (hY : (∑ i, y i ^ (1/(1-(1/a-1/Q)))) ≤ 1) :
    (∑ i, ∑ j, E i j*x j*y i) ≤ 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := interpolation_weight_relations Q a hQ ha haQ
  exact normalized_matrix_bilinear_interpolation E x y
    (Q/(Q-1)) a (1/(1-(1/a-1/Q))) (1/a-1/Q) (1-1/a) (1/Q)
    he hx hy h1.le h2 h3 h4 h5 h6 h7 hrow hcol hX hY

#print axioms interpolation_three_factor
#print axioms normalized_matrix_bilinear_interpolation
#print axioms interpolation_weight_relations
#print axioms interlace_normalized_matrix_interpolation

end PTInterlace


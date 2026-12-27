import LPChunks.Main08
import LPChunks.Main16
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Monotonicity of finite counting-measure norms in power-budget
form. No cardinality factor is introduced. -/
theorem finite_power_budget_mono {I : Type*} [Fintype I]
    (x : I → ℝ) (p r C : ℝ) (hp : 0 < p) (hpr : p ≤ r)
    (hC : 0 < C) (h : (∑ i, |x i|^p) ≤ C^p) :
    (∑ i, |x i|^r) ≤ C^r := by
  have hn : (∑ i, (|x i|/C)^p) ≤ 1 := by
    simp only [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC p)).2 h
  have hunit : ∀ i, |x i|/C ≤ 1 := by
    intro i
    have hi : (|x i|/C)^p ≤ ∑ j : I, (|x j|/C)^p :=
      Finset.single_le_sum (fun j _ =>
        Real.rpow_nonneg (div_nonneg (abs_nonneg (x j)) hC.le) p)
        (Finset.mem_univ i)
    have hi' : (|x i|/C)^p ≤ (1 : ℝ)^p := by
      rw [Real.one_rpow]
      exact hi.trans hn
    exact (Real.rpow_le_rpow_iff (div_nonneg (abs_nonneg _) hC.le) zero_le_one hp).1 hi'
  have hr : (∑ i, (|x i|/C)^r) ≤ 1 := by
    apply le_trans _ hn
    exact Finset.sum_le_sum (fun i _ =>
      Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg (abs_nonneg _) hC.le) (hunit i) hp.le hpr)
  simp only [Real.div_rpow (abs_nonneg _) hC.le] at hr
  rw [← Finset.sum_div] at hr
  exact (div_le_one (Real.rpow_pos_of_pos hC r)).1 hr

/-- Triangle inequality for finite power budgets, proved by convexity
after normalization by the two positive radii. -/
theorem finite_power_budget_add {I : Type*} [Fintype I]
    (x y : I → ℝ) (p A B : ℝ) (hp : 1 ≤ p)
    (hA : 0 < A) (hB : 0 < B)
    (hx : (∑ i, |x i|^p) ≤ A^p) (hy : (∑ i, |y i|^p) ≤ B^p) :
    (∑ i, |x i+y i|^p) ≤ (A+B)^p := by
  have hAB : 0 < A+B := add_pos hA hB
  let a := A/(A+B)
  let b := B/(A+B)
  have ha : 0 ≤ a := div_nonneg hA.le hAB.le
  have hb : 0 ≤ b := div_nonneg hB.le hAB.le
  have hab : a+b=1 := by
    dsimp [a,b]
    rw [← add_div, div_self (ne_of_gt hAB)]
  have hnx : (∑ i, |x i/A|^p) ≤ 1 := by
    simp only [abs_div, abs_of_pos hA, Real.div_rpow (abs_nonneg _) hA.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hA p)).2 hx
  have hny : (∑ i, |y i/B|^p) ≤ 1 := by
    simp only [abs_div, abs_of_pos hB, Real.div_rpow (abs_nonneg _) hB.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hB p)).2 hy
  have hterm : ∀ i, |(x i+y i)/(A+B)|^p ≤
      a*|x i/A|^p+b*|y i/B|^p := by
    intro i
    have he : (x i+y i)/(A+B)=a*(x i/A)+b*(y i/B) := by
      dsimp [a,b]
      field_simp [ne_of_gt hA,ne_of_gt hB,ne_of_gt hAB]; ring
    rw [he]
    exact abs_rpow_convex_step p (x i/A) (y i/B) a b hp ha hb hab
  have hs : (∑ i, |(x i+y i)/(A+B)|^p) ≤ 1 := by
    calc
      _ ≤ ∑ i, (a*|x i/A|^p+b*|y i/B|^p) :=
        Finset.sum_le_sum (fun i _ => hterm i)
      _ = a*(∑ i, |x i/A|^p)+b*(∑ i, |y i/B|^p) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ a*1+b*1 := add_le_add
        (mul_le_mul_of_nonneg_left hnx ha) (mul_le_mul_of_nonneg_left hny hb)
      _ = 1 := by simpa only [mul_one] using hab
  simp only [abs_div, abs_of_pos hAB, Real.div_rpow (abs_nonneg _) hAB.le] at hs
  rw [← Finset.sum_div] at hs
  exact (div_le_one (Real.rpow_pos_of_pos hAB p)).1 hs

/-- Combine the first term and the interpolated error in the normal
equation at any common larger exponent r. -/
theorem interlace_cross_power_budget
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ) (f : I → ℝ)
    (Q a r B X A : ℝ) (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q)
    (har : a ≤ r) (hbr : 1/(1/a-1/Q) ≤ r)
    (hB : 0 < B) (hX : 0 < X) (hA : 0 < A)
    (hrow : ∀ i, (∑ j, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hcol : ∀ j, (∑ i, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hx : (∑ j, |x j|^a) ≤ X^a)
    (hf : (∑ i, |f i|^a) ≤ A^a) :
    (∑ i, |f i-(∑ j, E i j*x j)|^r) ≤ (A+B*X)^r := by
  let b := 1/(1/a-1/Q)
  let g := fun i : I => -(∑ j, E i j*x j)
  obtain ⟨hb,_,_⟩ := interpolation_output_dual Q a hQ ha haQ
  have hg : (∑ i, |g i|^b) ≤ (B*X)^b := by
    dsimp [g,b]
    simp only [abs_neg]
    exact interlace_operator_power_bound E x Q a B X hQ ha haQ hB hX hrow hcol hx
  have hf' := finite_power_budget_mono f a r A (by linarith) har hA hf
  have hg' := finite_power_budget_mono g b r (B*X) (by change 0 < 1/(1/a-1/Q); linarith)
    hbr (mul_pos hB hX) hg
  have h := finite_power_budget_add f g r A (B*X) (by linarith) hA
    (mul_pos hB hX) hf' hg'
  simpa only [g,sub_eq_add_neg] using h

/-- Reciprocal gap gives the required upper bound on the interpolated
output exponent, with no rounding to an integer exponent. -/
theorem interlace_output_exponent_le (Q a r : ℝ)
    (hr : 0 < r) (hgap : 1/r ≤ 1/a-1/Q) :
    1/(1/a-1/Q) ≤ r := by
  have hpos : 0 < 1/a-1/Q := (one_div_pos.mpr hr).trans_le hgap
  apply (div_le_iff₀ hpos).2
  have h := (div_le_iff₀ hr).1 hgap
  simpa only [mul_comm] using h

#print axioms finite_power_budget_mono
#print axioms finite_power_budget_add
#print axioms interlace_cross_power_budget
#print axioms interlace_output_exponent_le

end PTInterlace


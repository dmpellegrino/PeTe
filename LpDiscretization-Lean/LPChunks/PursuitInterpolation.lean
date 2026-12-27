import LPChunks.Main16

open scoped BigOperators

namespace PTInterlace

/-- The exponents used by the finite matrix inequality. This covers
the interior range 1<a<Q needed for the cross-projection argument. -/
theorem interpolation_weight_relations_general
    (Q a : ℝ) (hQ : 1 < Q) (ha : 1 < a) (haQ : a < Q) :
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
theorem interlace_normalized_matrix_interpolation_general
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ) (y : I → ℝ)
    (Q a : ℝ) (hQ : 1 < Q) (ha : 1 < a) (haQ : a < Q)
    (he : ∀ i j, 0 ≤ E i j) (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hrow : ∀ i, (∑ j, E i j ^ (Q/(Q-1))) ≤ 1)
    (hcol : ∀ j, (∑ i, E i j ^ (Q/(Q-1))) ≤ 1)
    (hX : (∑ j, x j ^ a) ≤ 1)
    (hY : (∑ i, y i ^ (1/(1-(1/a-1/Q)))) ≤ 1) :
    (∑ i, ∑ j, E i j*x j*y i) ≤ 1 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := interpolation_weight_relations_general Q a hQ ha haQ
  exact normalized_matrix_bilinear_interpolation E x y
    (Q/(Q-1)) a (1/(1-(1/a-1/Q))) (1/a-1/Q) (1-1/a) (1/Q)
    he hx hy h1.le h2 h3 h4 h5 h6 h7 hrow hcol hX hY

/-- For the reciprocal-gap exponents, the output and dual exponents
satisfy the exact identity needed by the explicit norming vector. -/
theorem interpolation_output_dual_general (Q a : ℝ) (_hQ : 1 < Q)
    (ha : 1 < a) (haQ : a < Q) :
    let alpha := 1/a-1/Q
    let b := 1/alpha
    let d := 1/(1-alpha)
    1 < b ∧ 0 < d ∧ (b-1)*d=b := by
  dsimp only
  let alpha := 1/a-1/Q
  have hQ0 : 0 < Q := by linarith
  have ha0 : 0 < a := by linarith
  have hp : 0 < alpha := sub_pos.mpr (one_div_lt_one_div_of_lt ha0 haQ)
  have hlt : alpha < 1 := by
    dsimp [alpha]
    have h1 : 1/a < 1 := (div_lt_one ha0).2 ha
    have h2 : 0 < 1/Q := one_div_pos.mpr hQ0
    linarith
  have hd : 0 < 1-alpha := sub_pos.mpr hlt
  change 1 < 1/alpha ∧ 0 < 1/(1-alpha) ∧
    (1/alpha-1)*(1/(1-alpha))=1/alpha
  refine ⟨(lt_div_iff₀ hp).2 (by simpa using hlt), one_div_pos.mpr hd, ?_⟩
  field_simp [ne_of_gt hp,ne_of_gt hd]; ring

/-- Normalized operator interpolation, obtained by the finite dual
witness and the elementary bilinear interpolation inequality. -/
theorem interlace_normalized_operator_power_general
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ)
    (Q a : ℝ) (hQ : 1 < Q) (ha : 1 < a) (haQ : a < Q)
    (he : ∀ i j, 0 ≤ E i j) (hx : ∀ j, 0 ≤ x j)
    (hrow : ∀ i, (∑ j, E i j ^ (Q/(Q-1))) ≤ 1)
    (hcol : ∀ j, (∑ i, E i j ^ (Q/(Q-1))) ≤ 1)
    (hX : (∑ j, x j ^ a) ≤ 1) :
    (∑ i, (∑ j, E i j*x j)^(1/(1/a-1/Q))) ≤ 1 := by
  obtain ⟨hb,hd,hbd⟩ := interpolation_output_dual_general Q a hQ ha haQ
  apply normalized_positive_duality (fun i => ∑ j, E i j*x j)
    (1/(1/a-1/Q)) (1/(1-(1/a-1/Q))) hb hd hbd
  · intro i
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (he i j) (hx j))
  · intro y hy hY
    have h := interlace_normalized_matrix_interpolation_general E x y Q a hQ ha haQ
      he hx hy hrow hcol hX hY
    simpa only [Finset.sum_mul] using h

/-- Remove the unit normalization, allowing signed entries and input.
The positive constants B and X bound the row/column norms and the
input norm, respectively. The conclusion is the output power sum
bound with the exact product B X. -/
theorem interlace_operator_power_bound_general
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ)
    (Q a B X : ℝ) (hQ : 1 < Q) (ha : 1 < a) (haQ : a < Q)
    (hB : 0 < B) (hX : 0 < X)
    (hrow : ∀ i, (∑ j, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hcol : ∀ j, (∑ i, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hx : (∑ j, |x j|^a) ≤ X^a) :
    (∑ i, |∑ j, E i j*x j|^(1/(1/a-1/Q))) ≤ (B*X)^(1/(1/a-1/Q)) := by
  let s := Q/(Q-1)
  let b := 1/(1/a-1/Q)
  let A := fun i j => |E i j| /B
  let u := fun j => |x j| /X
  have hA : ∀ i j, 0 ≤ A i j := fun i j => div_nonneg (abs_nonneg _) hB.le
  have hu : ∀ j, 0 ≤ u j := fun j => div_nonneg (abs_nonneg _) hX.le
  have hrow' : ∀ i, (∑ j, A i j ^ s) ≤ 1 := by
    intro i
    dsimp [A]
    simp only [Real.div_rpow (abs_nonneg _) hB.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hB s)).2 (hrow i)
  have hcol' : ∀ j, (∑ i, A i j ^ s) ≤ 1 := by
    intro j
    dsimp [A]
    simp only [Real.div_rpow (abs_nonneg _) hB.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hB s)).2 (hcol j)
  have hx' : (∑ j, u j ^ a) ≤ 1 := by
    dsimp [u]
    simp only [Real.div_rpow (abs_nonneg _) hX.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hX a)).2 hx
  have h := interlace_normalized_operator_power_general A u Q a hQ ha haQ hA hu hrow' hcol' hx'
  obtain ⟨hb,_,_⟩ := interpolation_output_dual_general Q a hQ ha haQ
  have hb0 : 0 ≤ b := by change 0 ≤ 1/(1/a-1/Q); linarith
  have hBX : 0 < B*X := mul_pos hB hX
  have hsum : (∑ i, (|∑ j, E i j*x j| /(B*X))^b) ≤ 1 := by
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro i _
    apply Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hBX.le) _ hb0
    have ht : |∑ j, E i j*x j| ≤ ∑ j, |E i j| * |x j| := by
      simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun j => E i j*x j) Finset.univ)
    calc
      _ ≤ (∑ j, |E i j| * |x j|)/(B*X) :=
        div_le_div_of_nonneg_right ht hBX.le
      _ = ∑ j, A i j*u j := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [A,u]
        rw [div_mul_div_comm]
  simp only [Real.div_rpow (abs_nonneg _) hBX.le] at hsum
  rw [← Finset.sum_div] at hsum
  exact (div_le_one (Real.rpow_pos_of_pos hBX b)).1 hsum

#print axioms interpolation_weight_relations_general
#print axioms interlace_normalized_matrix_interpolation_general
#print axioms interpolation_output_dual_general
#print axioms interlace_normalized_operator_power_general
#print axioms interlace_operator_power_bound_general

end PTInterlace


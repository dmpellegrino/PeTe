import LPChunks.Main15
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Finite positive duality, with an explicit norming vector. The
normalization of the dual vector is proved rather than assumed. -/
theorem normalized_positive_duality {I : Type*} [Fintype I]
    (z : I → ℝ) (b d : ℝ) (hb : 1 < b) (_hd : 0 < d)
    (hbd : (b-1)*d=b) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) →
      (∑ i, y i ^ d) ≤ 1 → (∑ i, z i*y i) ≤ 1) :
    (∑ i, z i ^ b) ≤ 1 := by
  let S := ∑ i, z i ^ b
  change S ≤ 1
  by_contra! hS
  have hS0 : 0 < S := by linarith
  let R := S^(1/b)
  have hb0 : 0 < b := by linarith
  have hR : 0 < R := Real.rpow_pos_of_pos hS0 _
  have hRb : R^b = S := by
    dsimp [R]
    rw [← Real.rpow_mul hS0.le]
    have he : (1/b)*b=1 := by field_simp [ne_of_gt hb0]
    rw [he,Real.rpow_one]
  let y := fun i => (z i/R)^(b-1)
  have hy : ∀ i, 0 ≤ y i := fun i =>
    Real.rpow_nonneg (div_nonneg (hz i) hR.le) _
  have hySum : (∑ i, y i ^ d) = 1 := by
    calc
      _ = ∑ i, z i ^ b / R^b := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        rw [← Real.rpow_mul (div_nonneg (hz i) hR.le), hbd,
          Real.div_rpow (hz i) hR.le]
      _ = S / R^b := by rw [Finset.sum_div]
      _ = 1 := by rw [hRb,div_self (ne_of_gt hS0)]
  have hpair : (∑ i, z i*y i) = R := by
    calc
      _ = ∑ i, z i ^ b / R^(b-1) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [y]
        rw [Real.div_rpow (hz i) hR.le, ← mul_div_assoc]
        have he : z i*z i^(b-1)=z i^b := by
          calc
            _ = z i^(1:ℝ)*z i^(b-1) := by rw [Real.rpow_one]
            _ = z i^(1+(b-1)) :=
              (Real.rpow_add_of_nonneg (hz i) zero_le_one (by linarith)).symm
            _ = _ := by congr 1; ring
        rw [he]
      _ = S/R^(b-1) := by rw [Finset.sum_div]
      _ = R := by
        rw [← hRb, ← Real.rpow_sub hR b (b-1)]
        have he : b-(b-1)=1 := by ring
        rw [he, Real.rpow_one]
  have hh := h y hy hySum.le
  rw [hpair] at hh
  have hh' := Real.rpow_le_rpow hR.le hh hb0.le
  rw [hRb,Real.one_rpow] at hh'
  exact (not_le_of_gt hS) hh'

/-- For the reciprocal-gap exponents, the output and dual exponents
satisfy the exact identity needed by the explicit norming vector. -/
theorem interpolation_output_dual (Q a : ℝ) (_hQ : 2 ≤ Q)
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
theorem interlace_normalized_operator_power
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ)
    (Q a : ℝ) (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q)
    (he : ∀ i j, 0 ≤ E i j) (hx : ∀ j, 0 ≤ x j)
    (hrow : ∀ i, (∑ j, E i j ^ (Q/(Q-1))) ≤ 1)
    (hcol : ∀ j, (∑ i, E i j ^ (Q/(Q-1))) ≤ 1)
    (hX : (∑ j, x j ^ a) ≤ 1) :
    (∑ i, (∑ j, E i j*x j)^(1/(1/a-1/Q))) ≤ 1 := by
  obtain ⟨hb,hd,hbd⟩ := interpolation_output_dual Q a hQ ha haQ
  apply normalized_positive_duality (fun i => ∑ j, E i j*x j)
    (1/(1/a-1/Q)) (1/(1-(1/a-1/Q))) hb hd hbd
  · intro i
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (he i j) (hx j))
  · intro y hy hY
    have h := interlace_normalized_matrix_interpolation E x y Q a hQ ha haQ
      he hx hy hrow hcol hX hY
    simpa only [Finset.sum_mul] using h

/-- Remove the unit normalization, allowing signed entries and input.
The positive constants B and X bound the row/column norms and the
input norm, respectively. The conclusion is the output power sum
bound with the exact product B X. -/
theorem interlace_operator_power_bound
    {I K : Type*} [Fintype I] [Fintype K]
    (E : I → K → ℝ) (x : K → ℝ)
    (Q a B X : ℝ) (hQ : 2 ≤ Q) (ha : 1 < a) (haQ : a < Q)
    (hB : 0 < B) (hX : 0 < X)
    (hrow : ∀ i, (∑ j, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hcol : ∀ j, (∑ i, |E i j|^(Q/(Q-1))) ≤ B^(Q/(Q-1)))
    (hx : (∑ j, |x j|^a) ≤ X^a) :
    (∑ i, |∑ j, E i j*x j|^(1/(1/a-1/Q))) ≤ (B*X)^(1/(1/a-1/Q)) := by
  let s := Q/(Q-1)
  let b := 1/(1/a-1/Q)
  let A := fun i j => |E i j|/B
  let u := fun j => |x j|/X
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
  have h := interlace_normalized_operator_power A u Q a hQ ha haQ hA hu hrow' hcol' hx'
  obtain ⟨hb,_,_⟩ := interpolation_output_dual Q a hQ ha haQ
  have hb0 : 0 ≤ b := by change 0 ≤ 1/(1/a-1/Q); linarith
  have hBX : 0 < B*X := mul_pos hB hX
  have hsum : (∑ i, (|∑ j, E i j*x j|/(B*X))^b) ≤ 1 := by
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

#print axioms normalized_positive_duality
#print axioms interpolation_output_dual
#print axioms interlace_normalized_operator_power
#print axioms interlace_operator_power_bound

end PTInterlace


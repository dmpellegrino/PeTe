import Mathlib


namespace PTInterlace
open scoped BigOperators

/-- The conjugate exponent s=Q/(Q-1) satisfies both identities used
in the row and column estimates. -/
theorem normal_conjugate_exponents (Q : ℝ) (hQ : 2 ≤ Q) :
    let s := Q/(Q-1)
    1 < s ∧ (Q-1)*s = Q ∧ Q*(s-1) = s := by
  dsimp only
  have hd : 0 < Q-1 := by linarith
  refine ⟨(lt_div_iff₀ hd).2 (by linarith), ?_, ?_⟩
  · field_simp [ne_of_gt hd]
  · field_simp [ne_of_gt hd]

/-- Exact power of a normal coefficient; valid also for a vanishing
row evaluation and for the endpoint Q=2. -/
theorem normal_coefficient_power (Q lam z : ℝ) (hQ : 2 ≤ Q)
    (hlam : 0 ≤ lam) :
    let s := Q/(Q-1)
    |lam*(|z|^(Q-2)*z)|^s = lam^s*|z|^Q := by
  dsimp only
  obtain ⟨_,hs,_⟩ := normal_conjugate_exponents Q hQ
  have hnon : 0 ≤ |z|^(Q-2) := Real.rpow_nonneg (abs_nonneg z) _
  rw [abs_mul, abs_of_nonneg hlam, abs_mul, abs_of_nonneg hnon,
    Real.mul_rpow hlam (mul_nonneg hnon (abs_nonneg z))]
  have hbase : |z|^(Q-2)*|z| = |z|^(Q-1) := by
    calc
      _ = |z|^(Q-2)*|z|^(1:ℝ) := by rw [Real.rpow_one]
      _ = |z|^((Q-2)+1) :=
        (Real.rpow_add_of_nonneg (abs_nonneg z) (by linarith) zero_le_one).symm
      _ = _ := by congr 1; ring
  rw [hbase, ← Real.rpow_mul (abs_nonneg z), hs]

/-- The dimensionless coefficient inequality.  The bound lambda R^Q≤1
is weaker than the manuscript's multiplier bound by a factor of four,
but suffices for its stated common row/column norm bound. -/
theorem scaled_normal_coefficient_power_le
    (Q R lam z : ℝ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hlam : 0 ≤ lam) (hcap : lam*R^Q ≤ 1) :
    let s := Q/(Q-1)
    R^s * |lam*(|z|^(Q-2)*z)|^s ≤ lam*|z|^Q := by
  dsimp only
  let s := Q/(Q-1)
  obtain ⟨hs,_,hqs⟩ := normal_conjugate_exponents Q hQ
  change R^s * |lam*(|z|^(Q-2)*z)|^s ≤ _
  rw [normal_coefficient_power Q lam z hQ hlam]
  have hsp : 0 ≤ s-1 := by linarith
  have hp : (lam*R^Q)^(s-1) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg hlam (Real.rpow_nonneg hR.le _)) hcap hsp
  rw [Real.mul_rpow hlam (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le, hqs] at hp
  have hsplit : lam^s = lam*lam^(s-1) := by
    calc
      lam^s = lam^((1:ℝ)+(s-1)) := by congr 1; ring
      _ = lam^(1:ℝ)*lam^(s-1) :=
        Real.rpow_add_of_nonneg hlam zero_le_one hsp
      _ = _ := by rw [Real.rpow_one]
  change R^s * (lam^s*|z|^Q) ≤ _
  rw [hsplit]
  calc
    _ = (lam^(s-1)*R^s)*(lam*|z|^Q) := by ring
    _ ≤ 1*(lam*|z|^Q) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg hlam (Real.rpow_nonneg (abs_nonneg z) _))
    _ = _ := one_mul _

/-- Common finite-vector estimate for a row or column of the normal
matrix. The input is the weighted Q-moment budget and multiplier cap.
The conclusion is the corresponding conjugate-power sum bound. -/
theorem normal_vector_power_bound {I : Type*} [Fintype I]
    (Q R B : ℝ) (lam z : I → ℝ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hB : 1 ≤ B) (hlam : ∀ i, 0 ≤ lam i)
    (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hbudget : (∑ i, lam i*|z i|^Q) ≤ B) :
    let s := Q/(Q-1)
    R^s*(∑ i, |lam i*(|z i|^(Q-2)*z i)|^s) ≤ B^s := by
  dsimp only
  obtain ⟨hs,_,_⟩ := normal_conjugate_exponents Q hQ
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, lam i*|z i|^Q :=
      Finset.sum_le_sum (fun i _ =>
        scaled_normal_coefficient_power_le Q R (lam i) (z i) hQ hR (hlam i) (hcap i))
    _ ≤ B := hbudget
    _ = B^(1:ℝ) := (Real.rpow_one B).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB hs.le

/-- The stated l^s bound follows from the conjugate-power sum bound.
This form avoids depending on a specific finite l^p space model. -/
theorem normal_vector_norm_bound {I : Type*} [Fintype I]
    (Q R B : ℝ) (lam z : I → ℝ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hB : 1 ≤ B) (hlam : ∀ i, 0 ≤ lam i)
    (hcap : ∀ i, lam i*R^Q ≤ 1)
    (hbudget : (∑ i, lam i*|z i|^Q) ≤ B) :
    let s := Q/(Q-1)
    (∑ i, |lam i*(|z i|^(Q-2)*z i)|^s)^(1/s) ≤ B/R := by
  dsimp only
  let s := Q/(Q-1)
  let S := ∑ i, |lam i*(|z i|^(Q-2)*z i)|^s
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hs,_,_⟩ := normal_conjugate_exponents Q hQ
  have hs0 : 0 < s := by linarith
  have hpow : R^s*S ≤ B^s := normal_vector_power_bound Q R B lam z hQ hR hB hlam hcap hbudget
  have hroot := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hR.le _) hS) hpow (one_div_nonneg.mpr hs0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hS,
    ← Real.rpow_mul hR.le, ← Real.rpow_mul (by linarith : 0 ≤ B)] at hroot
  have he : s*(1/s) = 1 := by field_simp [ne_of_gt hs0]
  rw [he, Real.rpow_one, Real.rpow_one] at hroot
  change S^(1/s) ≤ B/R
  apply (le_div_iff₀ hR).2
  simpa [mul_comm] using hroot

#print axioms normal_conjugate_exponents
#print axioms normal_coefficient_power
#print axioms scaled_normal_coefficient_power_le
#print axioms normal_vector_power_bound
#print axioms normal_vector_norm_bound

end PTInterlace


import Scale68
noncomputable section
namespace Helson
open Real MvPolynomial Finset

theorem bayart_weight69 {n : ℕ} {w : ℝ} (hw : 0 ≤ w) (a : Fin n →₀ ℕ) :
    0 < d w a ∧ d w a ≤ (1+w)^a.degree := by
  have hp (k : ℕ) : 0 < b w k := Finset.prod_pos fun _ _ => by positivity
  have hb (k : ℕ) : b w k ≤ (1+w)^k := by
    calc
      b w k ≤ ∏ _i ∈ range k, (1+w) := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro i _
        exact add_le_add le_rfl (div_le_self hw (by simp))
      _ = _ := by simp
  have hd : ∑ j, a j = a.degree := by
    rw [Finsupp.degree]
    refine (Finset.sum_subset (subset_univ a.support) ?_).symm
    intro j _ hj
    simpa [Finsupp.mem_support_iff] using hj
  refine ⟨Finset.prod_pos (fun _ _ => hp _),?_⟩
  rw [← hd,← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => (hp _).le) (fun _ _ => hb _)

theorem bayart_upper69 {n m : ℕ} {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 2) (hm0 : 0 < m)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    √(haarMass64 2 P) ≤ √((2/r)^m) *
      (scaleConstant68 * (haarMass64 r P)^(1/r) / (m:ℝ)^((2/r-1)/4)) := by
  have hr0 : 0 < r := by linarith
  have hw : 0 ≤ 2/r-1 := sub_nonneg.mpr ((one_le_div hr0).mpr hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_upper68 hr hu hm0 P hm) (sqrt_nonneg _))
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (2/r)^m),parseval64,Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro a ha
  have hd : a.degree = m := by
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp ha) (hm.coeff_eq_zero hn)
  obtain ⟨hp,hb⟩ := bayart_weight69 hw a
  rw [hd,show 1+(2/r-1) = 2/r by ring] at hb
  unfold coeffMass64
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

#print axioms bayart_upper69
end Helson

import Bare65
noncomputable section
namespace Helson
open MvPolynomial
variable {n : ℕ}

theorem partial_coeff65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    {a : Fin n →₀ ℕ} (ha : a j ≠ 0) :
    coeff (a - Finsupp.single j 1) (pderiv j P) = coeff a P * (a j : ℂ) := by
  rw [← coeff_mul_X _ j, Finsupp.sub_add_single_one_cancel ha, mul_comm _ (X j)]
  conv => lhs; arg 2; arg 2; arg 2; rw [P.as_sum]
  rw [map_sum,Finset.mul_sum,coeff_sum]
  simp_rw [X_mul_pderiv_monomial,coeff_smul,nsmul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [mul_comm]
  · intro b _ h
    simp [coeff_monomial,h]
  · intro h
    rw [MvPolynomial.mem_support_iff,not_not] at h
    simp [h]

theorem partial_support65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    (pderiv j P).support = (P.support.filter (fun a => a j ≠ 0)).image
      (fun a => a - Finsupp.single j 1) := by
  ext b
  rw [MvPolynomial.mem_support_iff,Finset.mem_image]
  constructor
  · intro hb
    let a := b + Finsupp.single j 1
    have ha : a j ≠ 0 := by simp [a]
    have he : a - Finsupp.single j 1 = b := add_tsub_cancel_right _ _
    refine ⟨a,Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr ?_,ha⟩,he⟩
    rw [← he,partial_coeff65 P j ha] at hb
    exact left_ne_zero_of_mul hb
  · rintro ⟨a,h,rfl⟩
    obtain ⟨hP,ha⟩ := Finset.mem_filter.mp h
    rw [partial_coeff65 P j ha]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hP) (by exact_mod_cast ha)

#print axioms partial_coeff65
#print axioms partial_support65
end Helson

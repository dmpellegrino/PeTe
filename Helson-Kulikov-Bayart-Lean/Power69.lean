import Scale68
noncomputable section
namespace Helson
open MvPolynomial Finset
def power69 (n m : ℕ) : MvPolynomial (Fin n) ℂ := (∑ i : Fin n, X i)^m

theorem power_hom69 (n m : ℕ) : (power69 n m).IsHomogeneous m := by
  have h : (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℂ)).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X _ i)
  simpa only [power69,one_mul] using h.pow m

theorem power_step69 {n : ℕ} (m : ℕ) (a : Fin n →₀ ℕ) :
    coeff a (power69 n (m+1)) =
      ∑ i ∈ a.support, coeff (a - Finsupp.single i 1) (power69 n m) := by
  rw [power69,pow_succ,Finset.mul_sum,coeff_sum]
  simp only [coeff_mul_X',← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,power69]

theorem power_coeff69 {n m : ℕ} (s : Finset (Fin n)) (hs : s.card = m) :
    coeff (index67 s) (power69 n m) = (m.factorial : ℂ) := by
  induction m generalizing s with
  | zero =>
    have h : index67 s = 0 := by
      ext i
      simp [index67,Finset.card_eq_zero.mp hs]
    simp [h,power69]
  | succ m ih =>
    rw [power_step69,index_support67]
    have e (i) (hi : i ∈ s) : index67 s - Finsupp.single i 1 = index67 (s.erase i) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [index67,hi]
      · simp [index67,Finsupp.single_apply,hj,Ne.symm hj]
    calc
      _ = ∑ _i ∈ s, (m.factorial : ℂ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [e i hi,ih _ (by rw [card_erase_of_mem hi,hs]; simp)]
      _ = _ := by rw [sum_const,hs,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul]

theorem power_max69 {n : ℕ} (m : ℕ) (a : Fin n →₀ ℕ) :
    ‖coeff a (power69 n m)‖ ≤ (m.factorial : ℝ) ∧
    ‖coeff a (power69 n m)‖ ≤ (coeff a (power69 n m)).re := by
  induction m generalizing a with
  | zero => by_cases h : 0 = a <;> simp [power69,coeff_one,h]
  | succ m ih =>
    by_cases h : coeff a (power69 n (m+1)) = 0
    · rw [h]; simp
    have hd : a.degree = m+1 := by
      by_contra hn
      exact h ((power_hom69 n (m+1)).coeff_eq_zero hn)
    have hc : a.support.card ≤ m+1 := by
      rw [← hd,Finsupp.degree]
      simpa using (Finset.sum_le_sum (s := a.support)
        (f := fun _ => 1) (g := fun i => a i) (fun i hi => Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp hi)))
    rw [power_step69]
    constructor
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => (ih _).1)).trans ?_)
      rw [sum_const,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    · rw [Complex.re_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (ih _).2)

theorem power_sq69 (n m : ℕ) :
    haarMass64 2 (power69 n m) ≤ (m.factorial:ℝ)*(n:ℝ)^m := by
  have he : (∑ a ∈ (power69 n m).support, coeff a (power69 n m)) = (n:ℂ)^m := by
    have h := eval_eq (fun _ : Fin n => (1:ℂ)) (power69 n m)
    simp only [one_pow,prod_const_one,mul_one] at h
    rw [← h]
    simp [power69]
  rw [parseval64]
  have hr := congrArg Complex.re he
  rw [Complex.re_sum,show (n:ℂ)^m = (((n:ℝ)^m : ℝ) : ℂ) by simp,Complex.ofReal_re] at hr
  rw [← hr,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [sq]
  exact mul_le_mul (power_max69 m a).1 (power_max69 m a).2 (norm_nonneg _) (by positivity)

#print axioms power_hom69
#print axioms power_coeff69
#print axioms power_sq69
end Helson

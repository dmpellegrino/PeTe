import RosWeightedComplexMoment
open Finset
namespace RosWeighted
noncomputable section
variable {X I Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- A fixed row test expressed on the full probability space, so that
all choices of the tested rows share the same random phases. -/
theorem global_phase_mgf (S : Finset X) (v : I → X → ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (a : ℝ) (ha : 0 ≤ a)
    (hbudget : (∑ i, (∑ x, v i x)/(Fintype.card X:ℝ)) ≤ 1)
    (u : I → X → X → Q → ℝ)
    (hu : ∀ i s x, (∑ q, Real.exp (u i s x q))/(Fintype.card Q:ℝ) ≤ 1+a*v i x) :
    (∑ ω : (I → Equiv.Perm X) × (I × X → Q),
      Real.exp (∑ t : I × X, if t.2 ∈ S then u t.1 t.2 (ω.1 t.1 t.2) (ω.2 t) else 0)) /
        (Fintype.card ((I → Equiv.Perm X) × (I × X → Q)):ℝ) ≤ Real.exp (S.card * a) := by
  classical
  let f := fun (π : I → Equiv.Perm X) (t : I × X) (q : Q) =>
    Real.exp (if t.2 ∈ S then u t.1 t.2 (π t.1 t.2) q else 0)
  have hpoint (π : I → Equiv.Perm X) :
      (∑ q : I × X → Q, ∏ t : I × X, f π t (q t)) /
        (Fintype.card (I × X → Q):ℝ) ≤ ∏ i, ∏ s ∈ S, (1 + a * v i (π i s)) := by
    have hf := prod_univ_sum (fun _ : I × X => (univ : Finset Q)) (f π)
    rw [Fintype.piFinset_univ] at hf
    rw [← hf,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
    calc
      _ ≤ ∏ t : I × X, if t.2 ∈ S then (1 + a * v t.1 (π t.1 t.2)) else 1 := by
        apply prod_le_prod
        · intro t ht
          exact div_nonneg (sum_nonneg fun q _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
        · intro t ht
          by_cases h : t.2 ∈ S
          · simpa only [f,if_pos h] using hu t.1 t.2 (π t.1 t.2)
          · simp only [f,if_neg h,Real.exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
            exact le_of_eq (div_self (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card Q ≠ 0)))
      _ = _ := by
        rw [← univ_product_univ,prod_product]
        apply prod_congr rfl
        intro i hi
        rw [← prod_filter]
        congr
        ext s
        simp
  rw [Fintype.card_prod,Nat.cast_mul, ← univ_product_univ, sum_product, mul_comm ((Fintype.card (I → Equiv.Perm X):ℕ):ℝ),div_mul_eq_div_div, sum_div]
  simp_rw [Real.exp_sum]
  refine (div_le_div_of_nonneg_right (sum_le_sum fun π _ => hpoint π) (Nat.cast_nonneg _)).trans ?_
  exact permutation_joint_mgf S v hv a ha hbudget

#print axioms global_phase_mgf
end
end RosWeighted

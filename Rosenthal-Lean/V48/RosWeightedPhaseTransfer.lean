import RosWeightedJointMoment
open Finset
namespace RosWeighted
noncomputable section
variable {X I Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- Conditional averaging over independent phases, followed by independent
permutation averaging. The scalar phase estimate is the only input. -/
theorem phase_permutation_mgf (S : Finset X) (v : I → X → ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (a : ℝ) (ha : 0 ≤ a)
    (hbudget : (∑ i, (∑ x, v i x)/(Fintype.card X:ℝ)) ≤ 1)
    (u : I → ↥S → X → Q → ℝ)
    (hu : ∀ i s x, (∑ q, Real.exp (u i s x q))/(Fintype.card Q:ℝ) ≤ 1+a*v i x) :
    (∑ π : I → Equiv.Perm X,
      (∑ q : I × ↥S → Q, Real.exp (∑ t : I × ↥S, u t.1 t.2 (π t.1 t.2.val) (q t))) /
        (Fintype.card (I × ↥S → Q):ℝ)) /
      (Fintype.card (I → Equiv.Perm X):ℝ) ≤ Real.exp (S.card * a) := by
  classical
  have hpoint (π : I → Equiv.Perm X) :
      (∑ q : I × ↥S → Q, Real.exp (∑ t : I × ↥S, u t.1 t.2 (π t.1 t.2.val) (q t))) /
        (Fintype.card (I × ↥S → Q):ℝ) ≤ ∏ i, ∏ s ∈ S, (1 + a * v i (π i s)) := by
    simp_rw [Real.exp_sum]
    have hf := prod_univ_sum (fun _ : I × ↥S => (univ : Finset Q))
      (fun t q => Real.exp (u t.1 t.2 (π t.1 t.2.val) q))
    rw [Fintype.piFinset_univ] at hf
    rw [← hf,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
    calc
      _ ≤ ∏ t : I × ↥S, (1 + a * v t.1 (π t.1 t.2.val)) := by
        apply prod_le_prod
        · intro t ht
          exact div_nonneg (sum_nonneg fun q _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
        · exact fun t _ => hu t.1 t.2 _
      _ = _ := by
        rw [← univ_product_univ,prod_product]
        apply prod_congr rfl
        intro i hi
        exact prod_coe_sort S (fun s => 1 + a * v i (π i s))
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun π _ => hpoint π) (Nat.cast_nonneg _)) ?_
  exact permutation_joint_mgf S v hv a ha hbudget

#print axioms phase_permutation_mgf
end
end RosWeighted

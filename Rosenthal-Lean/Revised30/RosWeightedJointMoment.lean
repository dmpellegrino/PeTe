import RosWeightedSmallMoment
open Finset
namespace RosWeighted
noncomputable section
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

theorem permutation_joint_mgf (S : Finset X) (v : I → X → ℝ)
    (hv : ∀ i x, 0 ≤ v i x) (a : ℝ) (ha : 0 ≤ a)
    (hbudget : (∑ i, (∑ x, v i x)/(Fintype.card X:ℝ)) ≤ 1) :
    (∑ π : I → Equiv.Perm X, ∏ i, ∏ s ∈ S, (1 + a * v i (π i s))) /
      (Fintype.card (I → Equiv.Perm X):ℝ) ≤ Real.exp (S.card * a) := by
  classical
  have hf : (∑ π : I → Equiv.Perm X, ∏ i, ∏ s ∈ S, (1 + a * v i (π i s))) =
      ∏ i : I, ∑ σ : Equiv.Perm X, ∏ s ∈ S, (1 + a * v i (σ s)) := by
    rw [prod_univ_sum (fun _ : I => (univ : Finset (Equiv.Perm X)))
      (fun i σ => ∏ s ∈ S, (1 + a * v i (σ s)))]
    simp only [Fintype.piFinset_univ]
  rw [hf,Fintype.card_pi,Nat.cast_prod,← prod_div_distrib]
  calc
    _ ≤ ∏ i : I, Real.exp (S.card * (a * ((∑ x, v i x)/(Fintype.card X:ℝ)))) := by
      apply prod_le_prod
      · intro i hi
        apply div_nonneg
        · exact sum_nonneg fun σ _ => prod_nonneg fun s _ =>
            add_nonneg zero_le_one (mul_nonneg ha (hv i (σ s)))
        · positivity
      · exact fun i _ => permutation_mgf_majorant S (v i) (hv i) a ha
    _ = Real.exp (S.card * a * (∑ i, (∑ x, v i x)/(Fintype.card X:ℝ))) := by
      rw [← Real.exp_sum, mul_sum]
      congr 1
      apply sum_congr rfl
      intro i hi
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      simpa using mul_le_mul_of_nonneg_left hbudget (mul_nonneg (Nat.cast_nonneg _) ha))

#print axioms permutation_joint_mgf
end
end RosWeighted

import FarmerJohnson.CKBoxSum
namespace FarmerJohnson.CK
noncomputable section
theorem profile_total_le_boxes (n D : ℕ) (hn : 6≤n) (hD : 4≤D) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ (1/(4*(D:ℝ)))) ≤
      ∑ k ∈ Finset.Icc 1 (n-2), boxMass n D k := by
  classical
  let h := 1/(4*(D:ℝ))
  let F (p : LiftProfile n) (k : ℕ) :=
    if 5*k≤3*n ∧ p ∈ boxProfiles n k (k/D) then profileTerm h p else 0
  have hF (p : LiftProfile n) (k : ℕ) : 0 ≤ F p k := by
    unfold F
    split
    · exact profileTerm_nonneg _ _
    · exact le_rfl
  refine (stdK4_badExpansion_profile_bound h n).trans ?_
  calc
    ∑ p : LiftProfile n, profileTerm h p ≤ ∑ p : LiftProfile n, ∑ k ∈ Finset.Icc 1 (n-2), F p k := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : ProfileCondition h p
      · obtain ⟨k,hk,h1,h2⟩ := profile_box_cover D hD hn p hp
        have H := Finset.single_le_sum (f:=F p) (fun i _ => hF p i) hk
        simpa only [F,if_pos (And.intro h1 h2)] using H
      · simp only [profileTerm,if_neg hp,mul_zero]
        exact Finset.sum_nonneg (fun i _ => hF p i)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 5*k≤3*n
      · simp only [F,hk,true_and,boxMass,if_true,← Finset.sum_filter]
        have hh : (Finset.univ.filter fun p => p ∈ boxProfiles n k (k/D)) = boxProfiles n k (k/D) := by ext; simp
        rw [hh]
      · simp [F,hk,boxMass]

theorem profile_expansion_rate (n D : ℕ) (hn : 6≤n) (hD : 4≤D)
    (hnum : ∀ k : ℕ, 0<k → 5*k≤3*n → shortChooseSum n (k/D)^32 ≤ (n.choose k:ℝ)) :
    finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ (1/(4*(D:ℝ)))) ≤ 5/(n:ℝ) := by
  refine (profile_total_le_boxes n D hn hD).trans ?_
  have heq : Finset.Icc 1 (n-2) = insert 1 (Finset.Icc 2 (n-2)) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [heq,Finset.sum_insert (by simp)]
  apply sum_profile_decay n (by omega) (boxMass n D)
  · simpa using boxMass_le (n:=n) D 1 (by omega) (hnum 1 (by omega))
  · intro k hk hk'
    exact boxMass_le D k (by omega) (hnum k (by omega))
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.profile_total_le_boxes
#print axioms FarmerJohnson.CK.profile_expansion_rate

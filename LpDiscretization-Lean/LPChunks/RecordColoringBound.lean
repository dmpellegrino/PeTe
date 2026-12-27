import LPChunks.WeightedRecordBudget
import LPChunks.NonzeroProfileBudget

open scoped BigOperators

namespace PTWeightedRecord

/-- If each record satisfies its own coloring constraint, the
weighted Cauchy--Schwarz estimate controls their total discrepancy.
This is the final scalar aggregation in (4.5). -/
theorem coloring_record_sum_bound {C : Type*} [Fintype C]
    (d lam a : C → ℝ) (L E : ℝ)
    (hlam : ∀ c, 0 ≤ lam c) (ha : ∀ c, 0 ≤ a c)
    (hd : ∀ c, |d c| ≤ lam c * a c)
    (hL : (∑ c, (lam c)^2) ≤ L)
    (hE : (∑ c, (a c)^2) ≤ E) :
    |∑ c, d c| ≤ Real.sqrt (L*E) := by
  have hs : |∑ c, d c| ≤ ∑ c, lam c*a c := by
    calc
      _ ≤ ∑ c, |d c| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (Finset.univ : Finset C) d)
      _ ≤ _ := Finset.sum_le_sum (fun c _ => hd c)
  have hn : 0 ≤ ∑ c, lam c*a c :=
    Finset.sum_nonneg (fun c _ => mul_nonneg (hlam c) (ha c))
  have hsq := weighted_record_cs lam a L E hL hE
  have he : (∑ c, lam c*a c) ≤ Real.sqrt (L*E) := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hn] at h
    exact h
  exact hs.trans he

/-- Add the residual from approximating the original band. -/
theorem coloring_record_with_residual {C : Type*} [Fintype C]
    (d lam a : C → ℝ) (L E r R : ℝ)
    (hlam : ∀ c, 0 ≤ lam c) (ha : ∀ c, 0 ≤ a c)
    (hd : ∀ c, |d c| ≤ lam c * a c)
    (hL : (∑ c, (lam c)^2) ≤ L)
    (hE : (∑ c, (a c)^2) ≤ E) (hr : |r| ≤ R) :
    |(∑ c, d c)+r| ≤ Real.sqrt (L*E)+R :=
  (abs_add_le _ _).trans
    (add_le_add (coloring_record_sum_bound d lam a L E hlam ha hd hL hE) hr)

#print axioms coloring_record_sum_bound
#print axioms coloring_record_with_residual

open PTGraphs

/-- Unit mass at each root bounds the number of records of each profile.
A record may have several roots. -/
theorem profile_count_of_rooted_mass {I H : Type*} {J : Type}
    [Fintype I] [DecidableEq I] [DecidableEq H] [Fintype J] [DecidableEq J]
    (S : Finset H) (F : I → Finset H) (nu : H → J → ℕ)
    (cost : (J → ℕ) → ℝ) (hcover : ∀ r ∈ S, ∃ i, r ∈ F i)
    (hmass : ∀ i, (∑ r ∈ F i, Real.exp (-cost (nu r))) ≤ 1)
    (a : J → ℕ) :
    ((S.filter (fun r => nu r = a)).card : ℝ) ≤
      (Fintype.card I : ℝ) * Real.exp (cost a) := by
  classical
  let A := fun i => (F i).filter (fun r => nu r = a)
  apply profile_global_entropy _ A (cost a)
  · intro r hr
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,hi⟩ := hcover r hs
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  · intro i
    have h : ((A i).card : ℝ) * Real.exp (-cost a) ≤ 1 := by
      calc
        _ = ∑ _r ∈ A i, Real.exp (-cost a) := by simp
        _ = ∑ r ∈ A i, Real.exp (-cost (nu r)) := by
          apply Finset.sum_congr rfl
          intro r hr
          have he : nu r = a := (Finset.mem_filter.mp hr).2
          rw [he]
        _ ≤ ∑ r ∈ F i, Real.exp (-cost (nu r)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Real.exp_nonneg _)
        _ ≤ 1 := hmass i
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    simpa only [one_mul] using (div_le_iff₀ (Real.exp_pos (cost a))).mp h

/-- The same threshold applies to all realizations of a given profile. -/
theorem rooted_profile_lm_budget {I H : Type*} {J : Type}
    [Fintype I] [DecidableEq I] [DecidableEq H] [Fintype J] [DecidableEq J]
    (S : Finset H) (F : I → Finset H) (nu : H → J → ℕ)
    (cost : (J → ℕ) → ℝ) (hc : ∀ a, 0 ≤ cost a)
    (hnz : ∀ r ∈ S, nu r ≠ 0) (hcover : ∀ r ∈ S, ∃ i, r ∈ F i)
    (hmass : ∀ i, (∑ r ∈ F i, Real.exp (-cost (nu r))) ≤ 1) :
    let q : ℝ := 1/(128*((Fintype.card J : ℝ)+1))
    (∑ r ∈ S, Real.exp (-(profileLMThreshold q cost (nu r))^2/16)) ≤
      (Fintype.card I : ℝ)/64 :=
  explicit_record_lm_budget S nu cost (Fintype.card I : ℝ)
    (Nat.cast_nonneg _) hc hnz
    (profile_count_of_rooted_mass S F nu cost hcover hmass)

/-- For the records of an individual test, conservation of occurrences
controls the discrepancy with the same profile thresholds. -/
theorem coloring_lm_profile_with_residual {C : Type*} {J : Type}
    [Fintype C] [Fintype J] (nu : C → J → ℕ) (K : J → ℕ)
    (L : J → ℝ) (d a : C → ℝ) (q E r R : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (hL : ∀ j, 0 ≤ L j)
    (hnu : ∀ j, (∑ c, nu c j) ≤ K j) (ha : ∀ c, 0 ≤ a c)
    (hd : ∀ c, |d c| ≤ profileLMThreshold q
      (fun b => ∑ j, (b j : ℝ)*L j) (nu c) * a c)
    (hE : (∑ c, (a c)^2) ≤ E) (hr : |r| ≤ R) :
    |(∑ c, d c)+r| ≤ Real.sqrt ((16*∑ j, (K j : ℝ)*(L j-Real.log q))*E)+R :=
  coloring_record_with_residual d
    (fun c => profileLMThreshold q (fun b => ∑ j, (b j : ℝ)*L j) (nu c)) a
    (16*∑ j, (K j : ℝ)*(L j-Real.log q)) E r R
    (fun _ => Real.sqrt_nonneg _) ha hd
    (profile_lm_squared_budget Finset.univ nu K L q hq hq1 hL hnu) hE hr

#print axioms profile_count_of_rooted_mass
#print axioms rooted_profile_lm_budget
#print axioms coloring_lm_profile_with_residual

end PTWeightedRecord


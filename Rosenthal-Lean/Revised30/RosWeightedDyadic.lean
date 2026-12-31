import RosWeightedUpperAlgebra
open Finset
namespace RosWeighted
noncomputable section
/-- Maximal admissible dyadic length, including the zero-weight case. -/
theorem exists_dyadic_length {p w : ℝ} (hp : 2 < p) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ l : ℕ, 0 < l ∧ l ≤ n ∧ (∃ e : ℕ, l = 2^e) ∧
      (l:ℝ)^alpha p*w ≤ 1 ∧
      (2*l ≤ n → 1 < (2*(l:ℝ))^alpha p*w) := by
  classical
  let s := (range (n+1)).filter (fun l : ℕ => (∃ e : ℕ, l = 2^e) ∧ (l:ℝ)^alpha p*w ≤ 1)
  have hs : 1 ∈ s := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega), ⟨⟨0, by norm_num⟩, by simpa using hw1⟩⟩
  let l := s.max' ⟨1,hs⟩
  have hl := mem_filter.mp (s.max'_mem ⟨1,hs⟩)
  have hln : l ≤ n := by have := mem_range.mp hl.1; omega
  obtain ⟨⟨e,he⟩,hfit⟩ := hl.2
  change l = 2^e at he
  have hlpos : 0 < l := by rw [he]; positivity
  refine ⟨l,hlpos,hln,⟨e,he⟩,hfit,?_⟩
  intro h2
  by_contra hh
  have hh' : (2*(l:ℝ))^alpha p*w ≤ 1 := le_of_not_gt hh
  have hm : 2*l ∈ s := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),⟨⟨e+1,?_⟩,?_⟩⟩
    · rw [he,pow_succ]; ring
    · simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh'
  have hmax := s.le_max' (2*l) hm
  change 2*l ≤ l at hmax
  omega

/-- Any list length with budget at most c obeys the rank bound from the
small-entries step in the manuscript. The finite ordered prefix is enough. -/
theorem rank_budget {p M c : ℝ} (hp : 2 < p) (hM : 0 < M) (hc : 0 ≤ c)
    {J : ℕ} (l : Fin J → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hm : Antitone l)
    (hbudget : ∑ j, (l j/M)^(1/(p-1)) ≤ c) (j : Fin J) :
    ((j.val+1:ℕ):ℝ)*(l j/M)^(1/(p-1)) ≤ c := by
  have he : 0 ≤ 1/(p-1) := div_nonneg zero_le_one (by linarith)
  have hnonneg (k : Fin J) : 0 ≤ (l k/M)^(1/(p-1)) :=
    Real.rpow_nonneg (div_nonneg (hl k) hM.le) _
  have hsum : ∑ k ∈ Iic j, (l j/M)^(1/(p-1)) ≤ ∑ k ∈ Iic j, (l k/M)^(1/(p-1)) := by
    apply sum_le_sum
    intro k hk
    exact Real.rpow_le_rpow (div_nonneg (hl j) hM.le) (div_le_div_of_nonneg_right (hm (mem_Iic.mp hk)) hM.le) he
  have hfull : ∑ k ∈ Iic j, (l k/M)^(1/(p-1)) ≤ ∑ k, (l k/M)^(1/(p-1)) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hnonneg k)
  rw [sum_const, Fin.card_Iic, nsmul_eq_mul] at hsum
  exact hsum.trans (hfull.trans hbudget)

#print axioms exists_dyadic_length
#print axioms rank_budget
end
end RosWeighted

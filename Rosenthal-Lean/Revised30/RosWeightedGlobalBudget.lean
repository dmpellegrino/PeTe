import RosWeightedGrouping
open Finset
namespace RosWeighted
noncomputable section

/-- The complete dyadic grouping budget for the tail coordinates,
including the incomplete blocks at each level. Counts are encoded by
fibers of the selected dyadic exponents. -/
theorem global_grouping_budget {p : ℝ} (hp : 2 < p) {n : ℕ} (hn : 0 < n)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) :
    ∃ exp : Fin n → ℕ,
      (∀ i, 2^(exp i) ≤ n ∧ ((2:ℝ)^(exp i))^alpha p*w i ≤ 1) ∧
      ∑ e ∈ range (Nat.log 2 n+1),
        (⌈(((univ.filter (fun i : Fin n => exp i = e)).card:ℝ)/(2:ℝ)^e)⌉₊:ℝ)*
          ((2:ℝ)^e)^(1/(p-1)) ≤
      (2:ℝ)^(alpha p*(2*p/(p-1)))*(∑ i, w i^(2*p/(p-1)))+
        (n:ℝ)^(1/(p-1))*((2:ℝ)^(1/(p-1))/((2:ℝ)^(1/(p-1))-1)+2) := by
  classical
  let d := Nat.log 2 n
  let r := 1/(p-1)
  let C := (2:ℝ)^(alpha p*(2*p/(p-1)))
  have hr : 0 < r := div_pos one_pos (by linarith)
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hlen (i : Fin n) : ∃ e : ℕ, 2^e ≤ n ∧ ((2:ℝ)^e)^alpha p*w i ≤ 1 ∧
      (2*2^e ≤ n → 1 < (2*(2:ℝ)^e)^alpha p*w i) := by
    obtain ⟨l,hl,hlN,⟨e,he⟩,hfit,hmax⟩ := exists_dyadic_length hp (hw i) (hw1 i) hn
    refine ⟨e,?_,?_,?_⟩
    · simpa only [he] using hlN
    · rw [he, Nat.cast_pow, Nat.cast_ofNat] at hfit
      exact hfit
    · rw [he, Nat.cast_pow, Nat.cast_ofNat] at hmax
      exact hmax
  choose exp hex using hlen
  refine ⟨exp,fun i => ⟨(hex i).1,(hex i).2.1⟩,?_⟩
  let m := fun e : ℕ => (univ.filter (fun i : Fin n => exp i=e)).card
  let B := fun e : ℕ => ∑ i ∈ univ.filter (fun i : Fin n => exp i=e), w i^(2*p/(p-1))
  have hB (e : ℕ) : 0 ≤ B e := sum_nonneg fun i _ => Real.rpow_nonneg (hw i) _
  have hsmall (e : ℕ) (he : e < d) :
      (⌈(m e:ℝ)/(2:ℝ)^e⌉₊:ℝ)*((2:ℝ)^e)^r ≤ C*B e+((2:ℝ)^e)^r := by
    have h2 : 2*2^e ≤ n := by
      rw [mul_comm, ← pow_succ]
      exact Nat.pow_le_of_le_log hn.ne' (by omega)
    have hsum : (m e:ℝ)*((2:ℝ)^e)^(r-1) ≤ C*B e := by
      unfold m B
      rw [← nsmul_eq_mul, ← sum_const, mul_sum]
      apply sum_le_sum
      intro i hi
      have hie := (mem_filter.mp hi).2
      have hh := (hex i).2.2 (by rwa [hie])
      rw [hie] at hh
      exact dyadic_cost hp (by positivity) (hw i) hh
    have h := grouping_cost (r:=r) (m:=m e) (l:=2^e) (by positivity)
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    exact h.trans (add_le_add_right hsum _)
  have htopN : n < 2*2^d := by
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hmN : m d ≤ n := by
    unfold m
    exact (card_filter_le _ _).trans_eq (by simp)
  have htop := largest_group_cost (r:=r) (l:=2^d) (by positivity) hmN htopN
  simp only [Nat.cast_pow,Nat.cast_ofNat] at htop
  have hdN : (2:ℝ)^d ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have htop' := htop.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hdN hr.le) (by norm_num : (0:ℝ) ≤ 2))
  have hweights : ∑ e ∈ range d, B e ≤ ∑ i, w i^(2*p/(p-1)) := by
    unfold B
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => Real.rpow_nonneg (hw i) _)
  have hpad : ∑ e ∈ range d, ((2:ℝ)^e)^r ≤ (n:ℝ)^r*((2:ℝ)^r/((2:ℝ)^r-1)) := by
    apply le_trans _ (dyadic_padding hr hn)
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun e _ _ => Real.rpow_nonneg (by positivity) _)
  change (∑ e ∈ range (d+1), (⌈(m e:ℝ)/(2:ℝ)^e⌉₊:ℝ)*((2:ℝ)^e)^r) ≤
    C*(∑ i, w i^(2*p/(p-1)))+(n:ℝ)^r*((2:ℝ)^r/((2:ℝ)^r-1)+2)
  rw [sum_range_succ]
  have hsum := sum_le_sum (s:=range d) (fun e he => hsmall e (mem_range.mp he))
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hh := add_le_add (hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hweights hC) hpad)) htop'
  convert hh using 1 <;> ring

#print axioms global_grouping_budget
end
end RosWeighted

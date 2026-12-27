import LPChunks.ConstrainedPursuit

open scoped BigOperators

namespace PTInterlace

/-- The sum of normal coefficients has cost at most the sum of
the individual costs, for any subadditive dual cost. -/
theorem pursuit_aggregate_normal_cost {I : Type*}
    (cost : (I → ℝ) → ℝ) (hzero : cost 0 = 0)
    (hadd : ∀ a b, cost (a+b) ≤ cost a+cost b)
    (b : ℕ → I → ℝ) (n : ℕ) :
    cost (∑ k ∈ Finset.range n, b k) ≤
      ∑ k ∈ Finset.range n, cost (b k) := by
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (hadd _ _).trans (add_le_add_right ih _)

/-- The threshold converts the squared coefficient budget directly
to the l1 budget, without choosing a Cauchy--Schwarz witness. -/
theorem pursuit_coefficient_l1
    (c : ℕ → ℝ) (e : ℝ) (n : ℕ) (he : 0 < e)
    (hc : ∀ k < n, e ≤ |c k|)
    (hs : (∑ k ∈ Finset.range n, (c k)^2) ≤ 1) :
    (∑ k ∈ Finset.range n, |c k|) ≤ 1/e := by
  apply (le_div_iff₀ he).2
  calc
    _ = ∑ k ∈ Finset.range n, (abs (c k)) * e := by rw [Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range n, (c k)^2 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← sq_abs (c k), pow_two]
      exact mul_le_mul_of_nonneg_left (hc k (Finset.mem_range.mp hk))
        (abs_nonneg _)
    _ ≤ 1 := hs

/-- Reconstruction of a terminal vector from the accumulated selected
and normal coefficients, using the actual one-step vector identities. -/
theorem pursuit_aggregate_identity {E I : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (G : I → E) (x : ℕ → E) (a b : ℕ → I → ℝ)
    (n : ℕ)
    (hstep : ∀ k < n, x k - x (k+1) =
      ∑ i, (a k i + b k i) • G i) :
    x 0 - x n =
      ∑ i, ((∑ k ∈ Finset.range n, a k i) +
        (∑ k ∈ Finset.range n, b k i)) • G i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hn := hstep n (Nat.lt_succ_self n)
    calc
      x 0 - x (n+1) = (x 0 - x n)+(x n - x (n+1)) := by abel
      _ = _ := by
        rw [hp, hn, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_smul]
        congr 1; ring

#print axioms pursuit_aggregate_normal_cost
#print axioms pursuit_coefficient_l1
#print axioms pursuit_aggregate_identity

end PTInterlace


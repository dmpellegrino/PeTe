import LPChunks.PursuitTrajectory

open scoped BigOperators

namespace PTInterlace

/-- The simultaneous squared-coefficient and normal-cost estimate
applies to the actual witnesses extracted from the trajectory. -/
theorem pursuit_chain_joint_budget {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} [Nonempty (Fin M)]
    (C : Set E) (G : Fin M → E) (cost : (Fin M → ℝ) → ℝ)
    (e T : ℝ) (n : ℕ) (x y : C) (hG : ∀ j, ‖G j‖ ≤ 1)
    (h : finiteDescentChain (constrainedMove C G cost e T) n x y) :
    ∃ z : ℕ → C, ∃ i : ℕ → Fin M, ∃ b : ℕ → Fin M → ℝ,
      z 0 = x ∧ z n = y ∧
      (∀ k < n, e < |@inner ℝ E _ (z k : E) (G (i k))|) ∧
      (∀ k < n, (z k : E)-(@inner ℝ E _ (z k : E) (G (i k))) • G (i k)-
        (z (k+1) : E) = ∑ j, b k j • G j) ∧
      (∑ k ∈ Finset.range n, (@inner ℝ E _ (z k : E) (G (i k)))^2) +
        2*T*(∑ k ∈ Finset.range n, cost (b k)) + ‖(y : E)‖^2 ≤ ‖(x : E)‖^2 := by
  obtain ⟨z,i,b,h0,hn,hs⟩ := pursuit_trajectory_witnesses C G cost e T n x y h
  refine ⟨z,i,b,h0,hn,fun k hk => (hs k hk).1,
    fun k hk => (hs k hk).2.1,?_⟩
  have hb := pursuit_total_budget (fun k => ‖(z k : E)‖^2)
    (fun k => @inner ℝ E _ (z k : E) (G (i k))) (fun k => cost (b k)) T n
    (fun k hk => pursuit_full_step (z k : E) (G (i k)) (z (k+1) : E)
      T (cost (b k)) (hG _) (hs k hk).2.2)
  simpa only [h0,hn] using hb

/-- Separate the two quantitative budgets for an initial vector of
norm at most one. Both estimates use the same trajectory. -/
theorem pursuit_separate_budgets (c b : ℕ → ℝ) (T e E : ℝ) (n : ℕ)
    (hT : 0 < T) (he : 0 < e) (hE : 0 ≤ E)
    (hb : ∀ k, 0 ≤ b k) (hc : ∀ k < n, e < |c k|)
    (h : (∑ k ∈ Finset.range n, (c k)^2) +
      2*T*(∑ k ∈ Finset.range n, b k)+E ≤ 1) :
    (n : ℝ)*e^2 ≤ 1 ∧ (∑ k ∈ Finset.range n, |c k|) ≤ 1/e ∧
      (∑ k ∈ Finset.range n, b k) ≤ 1/(2*T) := by
  have hbn : 0 ≤ 2*T*(∑ k ∈ Finset.range n, b k) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun k _ => hb k))
  have hcs : (∑ k ∈ Finset.range n, (c k)^2) ≤ 1 := by linarith
  exact ⟨pursuit_occurrence_bound c e n he hc hcs,
    pursuit_coefficient_l1 c e n he (fun k hk => (hc k hk).le) hcs,
    pursuit_normal_budget c b T E n hT hE h⟩

#print axioms pursuit_chain_joint_budget
#print axioms pursuit_separate_budgets

end PTInterlace


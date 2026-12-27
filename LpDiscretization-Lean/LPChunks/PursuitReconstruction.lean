import LPChunks.PursuitDualSum

open scoped BigOperators

namespace PTInterlace

/-- Reconstruct the starting vector using the actual ordered list
of chosen rows and the normal vectors. Repeated row indices are
allowed and the full list of occurrences is retained. -/
theorem pursuit_list_reconstruction {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}
    (G : Fin M → E) (z : ℕ → E) (i : ℕ → Fin M)
    (c : ℕ → ℝ) (b : ℕ → Fin M → ℝ) (n : ℕ)
    (hstep : ∀ k < n, z k-c k • G (i k)-z (k+1) =
      ∑ j, b k j • G j) :
    z 0-z n = (∑ k ∈ Finset.range n, c k • G (i k)) +
      ∑ k ∈ Finset.range n, ∑ j, b k j • G j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    have hs := hstep n (Nat.lt_succ_self n)
    have hn : z n-z (n+1) = c n • G (i n)+∑ j, b n j • G j := by
      rw [← hs]
      abel
    calc
      z 0-z (n+1) = (z 0-z n)+(z n-z (n+1)) := by abel
      _ = _ := by
        rw [hp, hn, Finset.sum_range_succ, Finset.sum_range_succ]
        abel

/-- The double sum of normal vectors is exactly the synthesis
of the accumulated coefficient vector. -/
theorem pursuit_normal_sum_synthesis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : ℕ}
    (G : Fin M → E) (b : ℕ → Fin M → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ j, b k j • G j) =
      ∑ j, (∑ k ∈ Finset.range n, b k j) • G j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_smul]

#print axioms pursuit_list_reconstruction
#print axioms pursuit_normal_sum_synthesis

end PTInterlace


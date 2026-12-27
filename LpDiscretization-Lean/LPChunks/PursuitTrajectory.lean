import LPChunks.PursuitComplete
import LPChunks.PursuitAggregation

open scoped BigOperators

namespace PTInterlace

/-- A finite descent chain retains its witnesses as indexed sequences.
The values outside the finite interval are irrelevant. -/
theorem descent_chain_sequence {X W : Type*} [Nonempty W]
    (step : X → X → W → Prop) (n : ℕ) (x y : X)
    (h : finiteDescentChain (fun u v => ∃ w, step u v w) n x y) :
    ∃ z : ℕ → X, ∃ w : ℕ → W,
      z 0 = x ∧ z n = y ∧ ∀ k < n, step (z k) (z (k+1)) (w k) := by
  classical
  induction n generalizing y with
  | zero =>
    change x = y at h
    exact ⟨fun _ => x, fun _ => Classical.choice inferInstance, rfl, h, by simp⟩
  | succ n ih =>
    change ∃ u, finiteDescentChain (fun a b => ∃ w, step a b w) n x u ∧
      (∃ w, step u y w) at h
    obtain ⟨u, hu, v, hv⟩ := h
    obtain ⟨z, w, hz0, hzn, hs⟩ := ih u hu
    let z' : ℕ → X := fun k => if k ≤ n then z k else y
    let w' : ℕ → W := fun k => if k < n then w k else v
    refine ⟨z', w', ?_, ?_, ?_⟩
    · simpa [z'] using hz0
    · simp [z']
    · intro k hk
      by_cases hkn : k < n
      · simpa [z', w', hkn, hkn.le, Nat.succ_le_of_lt hkn] using hs k hkn
      · have he : k = n := by omega
        subst k
        simpa [z', w', hzn] using hv

/-- Extract the actual row indices and the normal coefficient vectors
from a constrained chain; no independent hypothetical trajectory. -/
theorem pursuit_trajectory_witnesses {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} [Nonempty (Fin M)]
    (C : Set E) (G : Fin M → E) (cost : (Fin M → ℝ) → ℝ)
    (e T : ℝ) (n : ℕ) (x y : C)
    (h : finiteDescentChain (constrainedMove C G cost e T) n x y) :
    ∃ z : ℕ → C, ∃ i : ℕ → Fin M, ∃ b : ℕ → Fin M → ℝ,
      z 0 = x ∧ z n = y ∧ ∀ k < n,
      e < |@inner ℝ E _ (z k : E) (G (i k))| ∧
      (z k : E)-(@inner ℝ E _ (z k : E) (G (i k))) • G (i k)-
        (z (k+1) : E) = ∑ j, b k j • G j ∧
      @inner ℝ E _ (z (k+1) : E)
        ((z k : E)-(@inner ℝ E _ (z k : E) (G (i k))) • G (i k)-
          (z (k+1) : E)) = T*cost (b k) := by
  let step : C → C → (Fin M × (Fin M → ℝ)) → Prop := fun u v w =>
    e < |@inner ℝ E _ (u : E) (G w.1)| ∧
    (u : E)-(@inner ℝ E _ (u : E) (G w.1)) • G w.1-(v : E) =
      ∑ j, w.2 j • G j ∧
    @inner ℝ E _ (v : E)
      ((u : E)-(@inner ℝ E _ (u : E) (G w.1)) • G w.1-(v : E)) =
      T*cost w.2
  have hrel : constrainedMove C G cost e T = (fun u v => ∃ w, step u v w) := by
    funext u v
    apply propext
    constructor
    · rintro ⟨i, hi, b, hb, hn⟩
      exact ⟨(i,b), hi, hb, hn⟩
    · rintro ⟨⟨i,b⟩, hi, hb, hn⟩
      exact ⟨i, hi, b, hb, hn⟩
  rw [hrel] at h
  obtain ⟨z,w,h0,hn,hs⟩ := descent_chain_sequence step n x y h
  exact ⟨z,fun k => (w k).1,fun k => (w k).2,h0,hn,hs⟩

#print axioms descent_chain_sequence
#print axioms pursuit_trajectory_witnesses

end PTInterlace


import Tail74
namespace TypicalBH
open Filter Topology

theorem necessityFromFixedD (d : ℕ → ℕ) [∀ m, NeZero (d m)]
    (hf : ∀ n : ℕ, [NeZero n] → 2 ≤ n →
      ∃ u : ℝ, 0 < u ∧ ∀ᶠ m : ℕ in atTop, 1/2 ≤ tailD m n u)
    (hz : ∀ u : ℝ, 0 < u → Tendsto (fun m => tailD m (d m) u) atTop (𝓝 0)) :
    Tendsto d atTop atTop := by
  apply tendsto_atTop.2
  intro K
  induction K with
  | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact Eventually.of_forall (fun m => NeZero.pos (d m))
    let _ : NeZero k := ⟨hk⟩
    have h : ∃ u : ℝ, 0 < u ∧ ∀ᶠ m : ℕ in atTop, 1/2 ≤ tailD m k u := by
      by_cases h1 : k = 1
      · subst k
        refine ⟨1/2,by norm_num,?_⟩
        filter_upwards [eventually_gt_atTop 0] with m hm
        rw [tailOneD hm (by norm_num)]
        norm_num
      exact hf k (by omega)
    obtain ⟨u,hu,hb⟩ := h
    filter_upwards [ih,hb,(hz u hu).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with m hm hl ht
    have hne : d m ≠ k := by
      intro eq
      have heq : tailD m (d m) u = tailD m k u := by subst k; rfl
      rw [heq] at ht
      exact (not_lt.mpr hl) ht
    omega
#print axioms necessityFromFixedD
end TypicalBH

import Ratios
import Mathlib.Analysis.Complex.AbsMax
namespace TypicalBH
open Torus Metric Finset
theorem supBoundary {n : ℕ} (Λ : Finset (Fin n → ℕ)) (a : ↥Λ → ℂ) :
    supDisc Λ a = ⨆ z : T n, ‖poly Λ a z‖ := by
  let F := fun z : Fin n → ℂ => ∑ i : ↥Λ, a i * ∏ j, z j ^ i.val j
  let C := ⨆ z : T n, ‖poly Λ a z‖
  let _ : Nonempty Disc := ⟨⟨0, by simp [mem_closedBall]⟩⟩
  have ct : Continuous (poly Λ a) := by unfold poly; fun_prop
  have bound (s : Finset (Fin n)) (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1)
      (hs : ∀ j, j ∉ s → ‖z j‖ = 1) : ‖F z‖ ≤ C := by
    induction s using Finset.induction_on generalizing z with
    | empty =>
      let w : T n := fun j => ⟨z j, mem_sphere_zero_iff_norm.mpr (hs j (notMem_empty j))⟩
      exact le_ciSup (isCompact_range ct.norm).bddAbove w
    | @insert i s hi ih =>
      let f := fun t : ℂ => F (Function.update z i t)
      have hd : Differentiable ℂ f := by
        have hj (j : Fin n) : Differentiable ℂ (fun t : ℂ => Function.update z i t j) := by
          by_cases h : j = i
          · subst j; simp
          · simp [Function.update_of_ne h]
        unfold f F
        fun_prop
      have he : f (z i) = F z := by simp [f]
      rw [← he]
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball (x := (0:ℂ)) (r := 1)) hd.diffContOnCl ?_ ?_
      · intro t ht
        rw [frontier_ball (0:ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at ht
        apply ih
        · intro j
          by_cases h : j = i
          · subst j; simp [ht]
          · rw [Function.update_of_ne h]; exact hz j
        · intro j hj
          by_cases h : j = i
          · subst j; simp [ht]
          · rw [Function.update_of_ne h]
            exact hs j (by simp [h, hj])
      · rw [closure_ball (0:ℂ) (by norm_num : (1 : ℝ) ≠ 0), mem_closedBall, dist_zero_right]
        exact hz i
  apply le_antisymm
  · apply ciSup_le
    intro z
    exact bound univ (fun j => z j) (fun j => by
      simpa only [mem_closedBall, dist_zero_right] using (z j).property) (by simp)
  · let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    have cd : Continuous (discPoly Λ a) := by unfold discPoly; fun_prop
    apply ciSup_le
    intro z
    let w : Fin n → Disc := fun j => ⟨z j, by
      rw [mem_closedBall, dist_zero_right]; exact (Circle.norm_coe _).le⟩
    exact le_ciSup (isCompact_range cd.norm).bddAbove w
#print axioms supBoundary
end TypicalBH


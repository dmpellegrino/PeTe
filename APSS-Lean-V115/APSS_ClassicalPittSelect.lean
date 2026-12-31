import APSS_ClassicalPittBlock
import Mathlib.Order.Interval.Finset.Nat
open Set Filter
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- If pairs of coordinate blocks can be extracted arbitrarily far out,
recursion assembles a disjoint infinite family. -/
theorem pitt_block_selection_impossible {p q δ : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
    (hδ : 0 < δ)
    (H : ∀ a b : ℕ, ∃ c d : ℕ, a ≤ c ∧ b ≤ d ∧
      ∃ x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p), ‖x‖ ≤ 1 ∧
        (∀ i : ℕ, i < a ∨ c ≤ i → x i = 0) ∧
        δ ≤ ∑ i ∈ Finset.Ico b d, |T x i|^q) : False := by
  classical
  choose c d hca hdb x hx hsupport hmass using H
  let e : ℕ → (ℕ×ℕ) := Nat.rec (0,0) (fun n z => (c z.1 z.2,d z.1 z.2))
  have hstep₁ (n : ℕ) : (e n).1 ≤ (e (n+1)).1 := hca (e n).1 (e n).2
  have hstep₂ (n : ℕ) : (e n).2 ≤ (e (n+1)).2 := hdb (e n).1 (e n).2
  have hm₁ : Monotone (fun n => (e n).1) := monotone_nat_of_le_succ hstep₁
  have hm₂ : Monotone (fun n => (e n).2) := monotone_nat_of_le_succ hstep₂
  let y (n : ℕ) := x (e n).1 (e n).2
  let S (n : ℕ) := Finset.Ico (e n).2 (e (n+1)).2
  refine pitt_disjoint_blocks_impossible hq hqp T hδ y (fun n=>hx (e n).1 (e n).2) ?_ S ?_ ?_
  · intro i k l hkl
    rcases lt_or_gt_of_ne hkl with h|h
    · by_cases hi : i < (e l).1
      · exact Or.inr (hsupport (e l).1 (e l).2 i (Or.inl hi))
      · have hi' := (hm₁ (Nat.succ_le_of_lt h)).trans (Nat.le_of_not_gt hi)
        exact Or.inl (hsupport (e k).1 (e k).2 i (Or.inr hi'))
    · by_cases hi : i < (e k).1
      · exact Or.inl (hsupport (e k).1 (e k).2 i (Or.inl hi))
      · have hi' := (hm₁ (Nat.succ_le_of_lt h)).trans (Nat.le_of_not_gt hi)
        exact Or.inr (hsupport (e l).1 (e l).2 i (Or.inr hi'))
  · intro k l hkl
    apply Finset.disjoint_left.mpr
    intro i hik hil
    have hk := Finset.mem_Ico.mp hik
    have hl := Finset.mem_Ico.mp hil
    rcases lt_or_gt_of_ne hkl with h|h
    · exact (not_lt_of_ge ((hm₂ (Nat.succ_le_of_lt h)).trans hl.1)) hk.2
    · exact (not_lt_of_ge ((hm₂ (Nat.succ_le_of_lt h)).trans hk.1)) hl.2
  · intro k
    exact hmass (e k).1 (e k).2

#print axioms pitt_block_selection_impossible
end
end APSS

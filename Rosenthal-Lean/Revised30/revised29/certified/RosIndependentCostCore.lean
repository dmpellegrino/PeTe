import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Self-contained replay of the unchanged checkpoint definitions and distortion
scaling argument for the numerical cost F_D. This module does not substitute
for the checkpoint's theorem A; the matching assembly uses its explicit bounds. -/

open scoped ENNReal
open Finset
namespace RosIndependentCostCore
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
/-- Cost at a cutoff k, with Lean's zero-based indexing. -/
def costAt (w : Fin n → ℝ) (D : ℝ) (k : Fin (n+1)) : ℝ :=
  (k.val : ℝ)^(p.toReal/2) / D^p.toReal +
    (∑ i : Fin n, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0)^(p.toReal-1) /
      D^(2*p.toReal)

def F (w : Fin n → ℝ) (D : ℝ) : ℝ :=
  (n : ℝ) + sInf (Set.range (costAt p w D))

theorem F_attained (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (w : Fin n → ℝ) (d : ℝ) :
    ∃ k : Fin (n+1), F p w d = (n:ℝ)+costAt p w d k := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (univ : Finset (Fin (n+1))) (costAt p w d) univ_nonempty
  have hm (j : Fin (n+1)) : costAt p w d k ≤ costAt p w d j := hmin j (mem_univ j)
  have hb : BddBelow (Set.range (costAt p w d)) := ⟨_, by rintro _ ⟨j,rfl⟩; exact hm j⟩
  refine ⟨k,?_⟩
  unfold F
  congr 1
  exact le_antisymm (csInf_le hb (Set.mem_range_self k)) (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact hm j))

theorem F_le_cutoff (w : Fin n → ℝ) (d : ℝ) (k : Fin (n+1)) :
    F p w d ≤ (n:ℝ)+costAt p w d k := by
  unfold F
  have hb : BddBelow (Set.range (costAt p w d)) := Set.toFinite (Set.range (costAt p w d)) |>.bddBelow
  exact add_le_add_left (csInf_le hb (Set.mem_range_self k)) _
theorem F_scale (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d t : ℝ) (hd : 0 < d) (ht : 1 ≤ t) :
    F p w d ≤ t^(2*p.toReal)*F p w (t*d) := by
  let r := p.toReal
  let C := t^(2*r)
  have hr : 2 < r := hp
  have ht0 : 0 < t := by linarith
  have hC : 1 ≤ C := Real.one_le_rpow ht (by linarith)
  have hc : t^r ≤ C := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  obtain ⟨k,hk⟩ := F_attained p w (t*d)
  have hh := F_le_cutoff p w d k
  let A := (k.val:ℝ)^(r/2)
  let B := (∑ i : Fin n, if k.val ≤ i.val then w i^(2*r/(r-1)) else 0)^(r-1)
  have hA : 0 ≤ A := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0 ≤ B := by
    dsimp [B]
    exact Real.rpow_nonneg (sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | exact le_rfl) _
  change F p w (t*d) = (n:ℝ)+(A/(t*d)^r+B/(t*d)^(2*r)) at hk
  change F p w d ≤ (n:ℝ)+(A/d^r+B/d^(2*r)) at hh
  change F p w d ≤ C*F p w (t*d)
  rw [hk,Real.mul_rpow ht0.le hd.le,Real.mul_rpow ht0.le hd.le,mul_add,mul_add]
  have ht1 : 0 < t^r := Real.rpow_pos_of_pos ht0 _
  have hd1 : 0 < d^r := Real.rpow_pos_of_pos hd _
  have hd2 : 0 < d^(2*r) := Real.rpow_pos_of_pos hd _
  have hC0 : 0 < C := by linarith
  have h1 : A/d^r ≤ C*(A/(t^r*d^r)) := by
    rw [← mul_div_assoc]
    calc
      _ = (t^r*A)/(t^r*d^r) := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hA) (mul_nonneg ht1.le hd1.le)
  have h2 : B/d^(2*r) = C*(B/(t^(2*r)*d^(2*r))) := by
    change B/d^(2*r) = C*(B/(C*d^(2*r)))
    field_simp <;> ring
  have h3 : (n:ℝ) ≤ C*n := by nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact hh.trans (add_le_add h3 (add_le_add h1 h2.le))

#print axioms F_attained
#print axioms F_le_cutoff
#print axioms F_scale
end
end RosIndependentCostCore

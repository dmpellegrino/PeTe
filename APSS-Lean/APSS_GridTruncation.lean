import APSS_GridTopComparison
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A decreasing rearrangement of the moduli, with ties ordered by index. -/
def gridSort {d : ℕ} (w : Fin d → ℝ) : Equiv.Perm (Fin d) :=
  Tuple.sort (fun i => -|w i|)

/-- Extend the decreasing rearrangement by zero. The ranks start at zero. -/
def gridMagnitude {d : ℕ} (w : Fin d → ℝ) (r : ℕ) : ℝ :=
  if hr : r < d then |w (gridSort w ⟨r,hr⟩)| else 0

theorem gridMagnitude_nonneg {d : ℕ} (w : Fin d → ℝ) (r : ℕ) :
    0 ≤ gridMagnitude w r := by
  unfold gridMagnitude
  split <;> positivity

theorem gridMagnitude_antitone {d : ℕ} (w : Fin d → ℝ) : Antitone (gridMagnitude w) := by
  intro r s hrs
  by_cases hs : s < d
  · have hr : r < d := hrs.trans_lt hs
    rw [gridMagnitude,gridMagnitude,dif_pos hr,dif_pos hs]
    have H := Tuple.monotone_sort (fun i => -|w i|)
      (show (⟨r,hr⟩ : Fin d) ≤ ⟨s,hs⟩ from hrs)
    change -|w (gridSort w ⟨r,hr⟩)| ≤ -|w (gridSort w ⟨s,hs⟩)| at H
    linarith
  · rw [gridMagnitude,dif_neg hs]
    exact gridMagnitude_nonneg w r

theorem gridMagnitude_at_rank {d : ℕ} (w : Fin d → ℝ) (i : Fin d) :
    gridMagnitude w ((gridSort w).symm i).val = |w i| := by
  rw [gridMagnitude,dif_pos ((gridSort w).symm i).isLt]
  simp

theorem gridMagnitude_zero_tail {d : ℕ} (w : Fin d → ℝ) {r : ℕ} (hr : d ≤ r) :
    gridMagnitude w r = 0 := by simp [gridMagnitude,not_lt_of_ge hr]

/-- Sign chosen as +1 at zero; this choice does not affect a truncation. -/
def gridSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem gridSign_abs (x : ℝ) : |gridSign x| = 1 := by
  unfold gridSign
  split <;> norm_num

theorem gridSign_mul_abs (x : ℝ) : gridSign x*|x| = x := by
  unfold gridSign
  split
  · rw [abs_of_nonneg (by assumption),one_mul]
  · rw [abs_of_neg (by linarith),neg_one_mul,neg_neg]

def gridTruncation {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d) : ℝ :=
  gridSign (w i)*max (|w i|-gridMagnitude w R) 0

def gridDelta {d : ℕ} (w : Fin d → ℝ) (r : ℕ) : ℝ :=
  gridMagnitude w r-gridMagnitude w (r+1)

def gridHeadSupport {d : ℕ} (w : Fin d → ℝ) (R : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i => ((gridSort w).symm i).val < R

theorem gridDelta_nonneg {d : ℕ} (w : Fin d → ℝ) (r : ℕ) :
    0 ≤ gridDelta w r := sub_nonneg.mpr (gridMagnitude_antitone w (Nat.le_succ r))

theorem gridTruncation_zero {d : ℕ} (w : Fin d → ℝ) : gridTruncation w 0 = 0 := by
  funext i
  have H := gridMagnitude_antitone w (Nat.zero_le ((gridSort w).symm i).val)
  rw [gridMagnitude_at_rank] at H
  simp [gridTruncation,max_eq_right (sub_nonpos.mpr H)]

theorem gridTruncation_full {d : ℕ} (w : Fin d → ℝ) {R : ℕ} (hR : d ≤ R) :
    gridTruncation w R = w := by
  funext i
  rw [gridTruncation,gridMagnitude_zero_tail w hR,sub_zero,max_eq_left (abs_nonneg _),gridSign_mul_abs]

theorem gridTruncation_abs_le {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d) :
    |gridTruncation w R i| ≤ |w i| := by
  rw [gridTruncation,abs_mul,gridSign_abs,one_mul,abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [gridMagnitude_nonneg w R]) (abs_nonneg _)

theorem gridTruncation_abs_mono {d : ℕ} (w : Fin d → ℝ) : Monotone (fun R i => |gridTruncation w R i|) := by
  intro R T hRT i
  have H := gridMagnitude_antitone w hRT
  have hh (r : ℕ) : |gridTruncation w r i| = max (|w i|-gridMagnitude w r) 0 := by
    rw [gridTruncation,abs_mul,gridSign_abs,one_mul,abs_of_nonneg (le_max_right _ _)]
  change |gridTruncation w R i| ≤ |gridTruncation w T i|
  rw [hh,hh]
  exact max_le_max (by linarith) le_rfl

/-- Each truncation is a coordinatewise threshold, vanishing outside the head. -/
theorem gridTruncation_of_rank_lt {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d)
    (hi : ((gridSort w).symm i).val < R) :
    gridTruncation w R i = gridSign (w i)*(|w i|-gridMagnitude w R) := by
  have H := gridMagnitude_antitone w hi.le
  rw [gridMagnitude_at_rank] at H
  rw [gridTruncation,max_eq_left (sub_nonneg.mpr H)]

theorem gridTruncation_of_rank_ge {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d)
    (hi : R ≤ ((gridSort w).symm i).val) :
    gridTruncation w R i = 0 := by
  have H := gridMagnitude_antitone w hi
  rw [gridMagnitude_at_rank] at H
  rw [gridTruncation,max_eq_right (sub_nonpos.mpr H),mul_zero]

/-- Adjacent thresholds differ exactly by the signed rank increment on the
first r+1 coordinates, including ties. -/
theorem gridTruncation_increment {d : ℕ} (w : Fin d → ℝ) (r : ℕ) (i : Fin d) :
    gridTruncation w (r+1) i-gridTruncation w r i =
      if ((gridSort w).symm i).val < r+1 then gridSign (w i)*gridDelta w r else 0 := by
  by_cases hi : ((gridSort w).symm i).val < r+1
  · rw [if_pos hi,gridTruncation_of_rank_lt w _ i hi]
    by_cases hir : ((gridSort w).symm i).val < r
    · rw [gridTruncation_of_rank_lt w _ i hir,gridDelta]
      ring
    · have he : ((gridSort w).symm i).val = r := by omega
      rw [gridTruncation_of_rank_ge w _ i (by omega),sub_zero,gridDelta]
      have H := gridMagnitude_at_rank w i
      rw [he] at H
      rw [H]
  · rw [if_neg hi,gridTruncation_of_rank_ge w _ i (by omega),
      gridTruncation_of_rank_ge w _ i (by omega),sub_self]

theorem gridTruncation_increment_abs_le {d : ℕ} (w : Fin d → ℝ) (r : ℕ) (i : Fin d) :
    |gridTruncation w (r+1) i-gridTruncation w r i| ≤ gridDelta w r := by
  rw [gridTruncation_increment]
  split
  · rw [abs_mul,gridSign_abs,one_mul,abs_of_nonneg (gridDelta_nonneg w r)]
  · simpa using gridDelta_nonneg w r

/-- The head is a reindexed initial segment. -/
theorem gridHeadSupport_card {d : ℕ} (w : Fin d → ℝ) (R : ℕ) :
    (gridHeadSupport w R).card = min R d := by
  classical
  have H : gridHeadSupport w R =
      (Finset.univ.filter fun j : Fin d => j.val < R).map (gridSort w).toEmbedding := by
    ext i
    simp only [gridHeadSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨(gridSort w).symm i,h,(gridSort w).apply_symm_apply i⟩
    · rintro ⟨j,hj,rfl⟩
      simpa using hj
  rw [H,Finset.card_map]
  have he : (Finset.univ.filter fun j : Fin d => j.val < R) =
      Finset.univ.map (Fin.castLEEmb (Nat.min_le_right R d)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Fin.castLEEmb_apply]
    constructor
    · intro hi
      exact ⟨⟨i.val,lt_min hi i.isLt⟩,Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt.trans_le (Nat.min_le_left R d)
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- Nonzero increments have exactly the advertised head support. -/
theorem gridTruncation_increment_support {d : ℕ} (w : Fin d → ℝ) (r : ℕ)
    (hδ : 0 < gridDelta w r) (i : Fin d) :
    gridTruncation w (r+1) i-gridTruncation w r i ≠ 0 ↔ i ∈ gridHeadSupport w (r+1) := by
  rw [gridTruncation_increment]
  by_cases hi : ((gridSort w).symm i).val < r+1
  · rw [if_pos hi]
    have hs : gridSign (w i) ≠ 0 := by
      intro hh
      have H := gridSign_abs (w i)
      rw [hh,abs_zero] at H
      norm_num at H
    simp [gridHeadSupport,mul_ne_zero hs hδ.ne']
    omega
  · simp [gridHeadSupport,hi]
    omega

#print axioms gridMagnitude_nonneg
#print axioms gridMagnitude_antitone
#print axioms gridMagnitude_at_rank
#print axioms gridMagnitude_zero_tail
#print axioms gridSign_abs
#print axioms gridSign_mul_abs
#print axioms gridDelta_nonneg
#print axioms gridTruncation_zero
#print axioms gridTruncation_full
#print axioms gridTruncation_abs_le
#print axioms gridTruncation_abs_mono
#print axioms gridTruncation_of_rank_lt
#print axioms gridTruncation_of_rank_ge
#print axioms gridTruncation_increment
#print axioms gridTruncation_increment_abs_le
#print axioms gridHeadSupport_card
#print axioms gridTruncation_increment_support
end
end APSS

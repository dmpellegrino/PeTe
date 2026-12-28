import APSS_GridTruncation
import Mathlib.Data.Finset.Sort

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Any strictly increasing list of nonnegative integer ranks starts no earlier
than the initial segment of the same length. -/
theorem finStrictMono_rank_le {k d : ℕ} (f : Fin k → Fin d) (hf : StrictMono f) (i : Fin k) :
    i.val ≤ (f i).val := by
  have H (r : ℕ) (hr : r < k) : r ≤ (f ⟨r,hr⟩).val := by
    induction r with
    | zero => omega
    | succ r ih =>
      have hr' : r < k := by omega
      have hs : (f ⟨r,hr'⟩).val < (f ⟨r+1,hr⟩).val :=
        hf (show (⟨r,hr'⟩ : Fin k) < ⟨r+1,hr⟩ from Nat.lt_succ_self r)
      have hh := ih hr'
      omega
  exact H i.val i.isLt

/-- Decreasing rearrangement maximizes the sum over every subset of a prescribed size. -/
theorem gridSubset_le_sorted {d : ℕ} (w : Fin d → ℝ) (S : Finset (Fin d)) :
    (∑ i ∈ S, |w i|) ≤ ∑ r ∈ Finset.range S.card, gridMagnitude w r := by
  classical
  let T := S.map (gridSort w).symm.toEmbedding
  have hc : T.card = S.card := Finset.card_map _
  let f := T.orderEmbOfFin hc
  have hmap : T = Finset.univ.map f.toEmbedding := (T.map_orderEmbOfFin_univ hc).symm
  have he : (∑ i ∈ S, |w i|) = ∑ j ∈ T, gridMagnitude w j.val := by
    unfold T
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => (gridMagnitude_at_rank w i).symm
  rw [he,hmap,Finset.sum_map,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => gridMagnitude_antitone w (finStrictMono_rank_le f f.strictMono i)

/-- The top-coordinate sum is exactly the sum of the decreasing moduli,
with zero padding past the dimension. -/
theorem gridTopSum_eq_sorted {d : ℕ} (b : ℕ) (w : Fin d → ℝ) :
    gridTopSum b w = ∑ r ∈ Finset.range b, gridMagnitude w r := by
  apply le_antisymm
  · apply gridTopSum_le
    intro S hS
    exact (gridSubset_le_sorted w S).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hS)
        (fun r _ _ => gridMagnitude_nonneg w r))
  · classical
    let S := gridHeadSupport w b
    have hc : S.card ≤ b := by rw [gridHeadSupport_card]; exact Nat.min_le_left _ _
    have hS : S = (Finset.univ.filter fun j : Fin d => j.val < b).map (gridSort w).toEmbedding := by
      ext i
      simp only [S,gridHeadSupport,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Equiv.toEmbedding_apply]
      constructor
      · intro hi
        exact ⟨(gridSort w).symm i,hi,(gridSort w).apply_symm_apply i⟩
      · rintro ⟨j,hj,rfl⟩
        simpa using hj
    have hfilter : (Finset.univ.filter fun j : Fin d => j.val < b) =
        Finset.univ.map (Fin.castLEEmb (Nat.min_le_right b d)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map,Fin.castLEEmb_apply]
      constructor
      · intro hi
        exact ⟨⟨i.val,lt_min hi i.isLt⟩,Fin.ext rfl⟩
      · rintro ⟨j,rfl⟩
        exact j.isLt.trans_le (Nat.min_le_left b d)
    have he : (∑ i ∈ S, |w i|) = ∑ r ∈ Finset.range (min b d), gridMagnitude w r := by
      rw [hS,hfilter,Finset.sum_map,Finset.sum_map,← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      rw [gridMagnitude,dif_pos (j.isLt.trans_le (Nat.min_le_right b d))]
      rfl
    have htail : (∑ r ∈ Finset.range (min b d), gridMagnitude w r) =
        ∑ r ∈ Finset.range b, gridMagnitude w r := by
      apply Finset.sum_subset (Finset.range_subset_range.mpr (Nat.min_le_left b d))
      intro r hr hn
      exact gridMagnitude_zero_tail w (by
        have ha := Finset.mem_range.mp hr
        have hb : ¬ r < min b d := by simpa using hn
        omega)
    rw [← htail,← he]
    exact sum_abs_le_gridTopSum b w S hc

/-- The signed head vector used in the manuscript, zero off its initial ranks. -/
def gridSignedHead {d : ℕ} (w : Fin d → ℝ) (r : ℕ) (i : Fin d) : ℝ :=
  if i ∈ gridHeadSupport w r then gridSign (w i) else 0

theorem gridTruncation_increment_head {d : ℕ} (w : Fin d → ℝ) (r : ℕ) (i : Fin d) :
    gridTruncation w (r+1) i-gridTruncation w r i =
      gridDelta w r*gridSignedHead w (r+1) i := by
  rw [gridTruncation_increment,gridSignedHead]
  by_cases hi : ((gridSort w).symm i).val < r+1
  · have H : i ∈ gridHeadSupport w (r+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [if_pos hi,if_pos H,mul_comm]
  · have H : i ∉ gridHeadSupport w (r+1) := by simpa [gridHeadSupport] using hi
    rw [if_neg hi,if_neg H,mul_zero]

theorem gridTruncation_sum_heads {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d) :
    gridTruncation w R i = ∑ r ∈ Finset.range R, gridDelta w r*gridSignedHead w (r+1) i := by
  induction R with
  | zero => simp [gridTruncation_zero]
  | succ R ih =>
    rw [Finset.sum_range_succ,← ih,← gridTruncation_increment_head]
    ring

theorem gridSignedHead_dot_le {d : ℕ} (w z : Fin d → ℝ) (b : ℕ) :
    |∑ i, gridSignedHead w b i*z i| ≤ gridTopSum b z := by
  classical
  calc
    _ ≤ ∑ i, |gridSignedHead w b i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ gridHeadSupport w b, |z i| := by
      have H : gridHeadSupport w b = Finset.univ.filter (fun i => i ∈ gridHeadSupport w b) := by ext; simp
      conv_rhs => rw [H,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ gridHeadSupport w b <;> simp [gridSignedHead,hi,abs_mul,gridSign_abs]
    _ ≤ _ := sum_abs_le_gridTopSum _ _ _ (by rw [gridHeadSupport_card]; exact Nat.min_le_left _ _)

#print axioms finStrictMono_rank_le
#print axioms gridSubset_le_sorted
#print axioms gridTopSum_eq_sorted
#print axioms gridTruncation_increment_head
#print axioms gridTruncation_sum_heads
#print axioms gridSignedHead_dot_le
end
end APSS

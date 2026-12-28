import RosWeightedCutoff
import Mathlib.Order.Interval.Finset.Fin
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ}

/-- Weight tail with the cutoff indexed by an element of Fin n. -/
def tail (p : ℝ) (w : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ i, if k ≤ i then w i^(2*p/(p-1)) else 0

/-- A flat test vector, saturating the first k weighted coordinates. -/
theorem flat_vector {p : ℝ} (hp : 2 < p) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w) (k : Fin n) (hk : 0 < w k) :
    ∃ z : Fin n → ℝ,
      (∀ i, 0 ≤ z i) ∧
      (∀ i, w i^2*z i ≤ w k^(2*p/(p-1))) ∧
      (∑ i, w i^2*z i) = (k.val : ℝ)*w k^(2*p/(p-1)) + tail p w k ∧
      (∑ i, z i^p) ≤ ∑ i, w i^2*z i := by
  let b := w k^(2*p/(p-1))
  have hb : 0 < b := Real.rpow_pos_of_pos hk _
  have he : 0 ≤ 2*p/(p-1) := div_nonneg (by linarith) (by linarith)
  let z : Fin n → ℝ := fun i => if i < k then b/(w i)^2 else (w i)^(2/(p-1))
  have hh (i : Fin n) (hi : i < k) : 0 < w i := hk.trans_le (hm hi.le)
  have hpoint (i : Fin n) : w i^2*z i = if i < k then b else w i^(2*p/(p-1)) := by
    unfold z
    split
    · rename_i hi
      field_simp [ne_of_gt (hh i hi)]
    · exact (flat_test_tail hp (hw i)).2
  have hmono (i : Fin n) (hi : k ≤ i) : w i^(2*p/(p-1)) ≤ b :=
    Real.rpow_le_rpow (hw i) (hm hi) he
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold z
    split
    · exact div_nonneg hb.le (sq_nonneg _)
    · exact Real.rpow_nonneg (hw i) _
  · intro i
    rw [hpoint]
    split
    · exact le_rfl
    · rename_i hi
      exact hmono i (le_of_not_gt hi)
  · simp_rw [hpoint]
    unfold tail
    have h (i : Fin n) :
        (if i < k then b else w i^(2*p/(p-1))) =
        (if i < k then b else 0) + (if k ≤ i then w i^(2*p/(p-1)) else 0) := by
      by_cases hi : i < k
      · simp [hi, not_le_of_gt hi]
      · simp [hi, le_of_not_gt hi]
    simp_rw [h, sum_add_distrib]
    have hcard : (univ.filter fun i : Fin n => i < k) = Iio k := by ext i; simp
    rw [← sum_filter, hcard, sum_const, Fin.card_Iio, nsmul_eq_mul]
  · apply sum_le_sum
    intro i _
    rw [hpoint]
    unfold z
    split
    · rename_i hi
      exact flat_test_head hp (hh i hi) hb.le
        (Real.rpow_le_rpow (hw k) (hm hi.le) he)
    · exact (flat_test_tail hp (hw i)).1.le

#print axioms flat_vector
end
end RosWeighted

import RosWeightedMinTheoremA
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem F_antitone_distortion (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) {d e : ℝ} (hd : 0 < d) (hde : d ≤ e) :
    F p w e ≤ F p w d := by
  obtain ⟨k,hk⟩ := F_attained p w d
  rw [hk]
  apply (F_le_cutoff p w e k).trans
  apply add_le_add_left
  unfold costAt
  have he : 0 < e := hd.trans_le hde
  apply add_le_add
  · exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le hde (by linarith))
  · have hs : 0 ≤ ∑ i : Fin n, if k.val ≤ i.val then w i^(2*p.toReal/(p.toReal-1)) else 0 := by
      exact sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | exact le_rfl
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hs _)
      (Real.rpow_pos_of_pos hd _) (Real.rpow_le_rpow hd.le hde (by linarith))
#print axioms F_antitone_distortion
end
end RosWeighted

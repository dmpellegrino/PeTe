import RosWeightedSymmetricLower
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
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
theorem F_nonneg (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (d : ℝ) (hd : 0 < d) :
    (n:ℝ) ≤ F p w d := by
  obtain ⟨k,hk⟩ := F_attained p w d
  rw [hk]
  apply le_add_of_nonneg_right
  unfold costAt
  apply add_nonneg
  · positivity
  · apply div_nonneg _ (Real.rpow_nonneg hd.le _)
    apply Real.rpow_nonneg
    exact sum_nonneg fun i _ => by split <;> first | exact Real.rpow_nonneg (hw i) _ | exact le_rfl
theorem F_one_at_bounded (hp : 2 < p.toReal) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d M : ℝ) (hd : 1 ≤ d) (hM : d ≤ M) :
    F p w 1 ≤ M^(2*p.toReal)*F p w d := by
  have h := F_scale p hp w hw 1 d (by norm_num) hd
  rw [mul_one] at h
  have hF : 0 ≤ F p w d := (Nat.cast_nonneg n).trans (F_nonneg p w hw d (by linarith))
  exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) hM (by linarith)) hF)
#print axioms F_scale
#print axioms F_nonneg
#print axioms F_one_at_bounded
end
end RosWeighted

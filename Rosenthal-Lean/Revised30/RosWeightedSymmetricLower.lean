import RosWeightedSymmetricCost
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem symmetric_F_lower (hp : 2 < p.toReal) (w d : ℝ) (hw : 0 ≤ w) (hd : 0 < d) :
    (n:ℝ)+min ((n:ℝ)^(p.toReal/2)/d^p.toReal)
      ((n:ℝ)^(p.toReal-1)*w^(2*p.toReal)/d^(2*p.toReal)) ≤
    (2:ℝ)^(p.toReal-1)*F p (fun _ : Fin n => w) d := by
  let r := p.toReal
  let C := (2:ℝ)^(r-1)
  let A := (n:ℝ)^(r/2)/d^r
  let B := (n:ℝ)^(r-1)*w^(2*r)/d^(2*r)
  have hr : 2 < r := hp
  have hC : 1 ≤ C := Real.one_le_rpow (by norm_num) (by linarith)
  obtain ⟨k,hk⟩ := F_attained p (fun _ : Fin n => w) d
  rw [symmetric_cost_formula p hp w d hw] at hk
  let U := (k.val:ℝ)^(r/2)/d^r
  let V := ((n:ℝ)-(k.val:ℝ))^(r-1)*w^(2*r)/d^(2*r)
  have hkn : (k.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; exact div_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hkn) _) (Real.rpow_nonneg hw _)) (Real.rpow_nonneg hd.le _)
  have hcost : min A B ≤ C*(U+V) := by
    by_cases h : (n:ℝ) ≤ 2*(k.val:ℝ)
    · have ht := Real.rpow_le_rpow (Nat.cast_nonneg n) h (show 0 ≤ r/2 by linarith)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] at ht
      have hCq : (2:ℝ)^(r/2) ≤ C := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hA : A ≤ C*U := by
        dsimp [A,U]
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hd.le _)
        exact ht.trans (mul_le_mul_of_nonneg_right hCq (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      exact (min_le_left _ _).trans (hA.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) (by linarith)))
    · have ht := Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ) ≤ 2*((n:ℝ)-(k.val:ℝ)) by linarith) (show 0 ≤ r-1 by linarith)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hkn)] at ht
      have hB : B ≤ C*V := by
        dsimp [B,V,C]
        rw [← mul_div_assoc,← mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hw _)) (Real.rpow_nonneg hd.le _)
      exact (min_le_right _ _).trans (hB.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hU) (by linarith)))
  change F p (fun _ : Fin n => w) d = (n:ℝ)+(U+V) at hk
  change (n:ℝ)+min A B ≤ C*F p (fun _ : Fin n => w) d
  rw [hk,mul_add]
  exact add_le_add (by nlinarith [mul_nonneg (show 0 ≤ C-1 by linarith) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hcost
#print axioms symmetric_F_lower
end
end RosWeighted

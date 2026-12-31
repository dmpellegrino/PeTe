import APSS_MatrixCenterBound
import Mathlib.Tactic

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem sharp_finite_power_ball {n : ℕ} {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (x : MatrixTestBall n t) :
    (∑ i, |x.val i|^s)^(1/s) ≤ (n:ℝ)^(1/s-1/t) := by
  have ht : 0 < t := hs.trans hst
  have hθ : 0 < s/t := by positivity
  have hη : 0 < 1-s/t := by
    apply sub_pos.mpr
    exact (div_lt_one ht).mpr hst
  have hh := Real.holderConjugate_one_div hθ hη (by ring : s/t + (1-s/t) = 1)
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg
    (f := fun i : Fin n => |x.val i|^s) (g := fun _ : Fin n => 1)
    Finset.univ hh (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (fun i _ => zero_le_one)
  simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
     Fintype.card_fin, nsmul_eq_mul, mul_one, one_div_div, div_one] at H
  simp_rw [← Real.rpow_mul (abs_nonneg _), show s*(t/s)=t by field_simp] at H
  have H' : ∑ i, |x.val i|^s ≤ (n:ℝ)^(1-s/t) := by
    refine H.trans ?_
    have h := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) t)
      x.property (by positivity : 0 ≤ s/t)
    rw [Real.one_rpow] at h
    exact (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (one_mul _)
  have H'' := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) s) H' (by positivity : 0 ≤ 1/s)
  rw [← Real.rpow_mul (Nat.cast_nonneg n), show (1-s/t)*(1/s)=1/s-1/t by field_simp] at H''
  exact H''

def sharpDiagonal (n : ℕ) (i j : Fin n) : ℝ := if i=j then 1 else 0

def sharpDense (n : ℕ) (_i _j : Fin n) : ℝ := 1

theorem sharpDiagonal_dual {n : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    matrixDualSup s t (sharpDiagonal n) ≤ (n:ℝ)^(1/s-1/t) := by
  unfold matrixDualSup
  apply csSup_le ⟨_, Set.mem_range_self (matrixTestZero n t (hs.trans hst))⟩
  rintro _ ⟨b,rfl⟩
  have H (j : Fin n) : (∑ i, (b.val i * sharpDiagonal n i j)^2) = (b.val j)^2 := by
    rw [Finset.sum_eq_single j]
    · simp [sharpDiagonal]
    · intro i _ hij
      simp [sharpDiagonal,hij]
    · simp
  unfold matrixDualTest
  have HH (j : Fin n) : (∑ i, (b.val i * sharpDiagonal n i j)^2)^(s/2) = |b.val j|^s := by
    rw [H, ← sq_abs (b.val j), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _),
      show (2:ℝ)*(s/2)=s by ring]
  simp_rw [HH]
  exact sharp_finite_power_ball hs hst b

theorem sharpDense_dual {n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 2 < t) :
    matrixDualSup s t (sharpDense n) ≤ (n:ℝ)^(1/s+1/2-1/t) := by
  unfold matrixDualSup
  apply csSup_le ⟨_, Set.mem_range_self (matrixTestZero n t (by linarith))⟩
  rintro _ ⟨b,rfl⟩
  have H := sharp_finite_power_ball (by norm_num : (0:ℝ)<2) ht b
  have hB : 0 ≤ ∑ i, (b.val i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  simp_rw [Real.rpow_two,sq_abs] at H
  unfold matrixDualTest
  simp only [sharpDense,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hB _),
    ← Real.rpow_mul hB, show (s/2)*(1/s)=(1/2) by field_simp]
  have H' := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (Nat.cast_nonneg n) (1/s))
  refine H'.trans_eq ?_
  rw [← Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by positivity) (by
    apply sub_nonneg.mpr
    exact (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by linarith : 0<t) (by norm_num : (0:ℝ)<2)).mpr ht.le)]
  congr 1
  ring

#print axioms sharp_finite_power_ball
#print axioms sharpDiagonal_dual
#print axioms sharpDense_dual
end
end APSS

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RosIndependentMomentCore

/-- An elementary increment estimate for nonnegative independent sums.
For the probabilistic argument, the two terms on the right are then
integrated using independence and Hölder. -/
theorem increment (q a b : ℝ) (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^q ≤ a^q + (2:ℝ)^q * (b*a^(q-1) + b^q) := by
  by_cases hab : b ≤ a
  · by_cases ha0 : a = 0
    · have hb0 : b = 0 := by linarith
      simp [ha0,hb0,Real.zero_rpow (show q ≠ 0 by linarith)]
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let e := b/a
    have he : 0 ≤ e := div_nonneg hb ha
    have he1 : e ≤ 1 := (div_le_one ha').2 hab
    have h := (convexOn_rpow hq.le).2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
      (show (2:ℝ)∈Set.Ici 0 by norm_num) (sub_nonneg.mpr he1) he
      (by ring : 1-e+e=1)
    simp only [smul_eq_mul,Real.one_rpow,mul_one] at h
    rw [show (1-e)+e*2=1+e by ring] at h
    have heq : a+b = a*(1+e) := by dsimp [e]; field_simp <;> ring
    have he' : a^q*e = b*a^(q-1) := by
      rw [show a^q = a^(q-1)*a by rw [← Real.rpow_add_one ha0]; congr 1; ring]
      dsimp [e]
      field_simp <;> ring
    have hA : 0 ≤ a^q := Real.rpow_nonneg ha _
    have hB : 0 ≤ b^q := Real.rpow_nonneg hb _
    have hC : 0 ≤ (2:ℝ)^q := Real.rpow_nonneg (by norm_num) _
    calc
      (a+b)^q = a^q*(1+e)^q := by rw [heq,Real.mul_rpow ha (by linarith)]
      _ ≤ a^q*((1-e)+e*(2:ℝ)^q) := mul_le_mul_of_nonneg_left h hA
      _ = a^q - a^q*e + (2:ℝ)^q*(a^q*e) := by ring
      _ ≤ _ := by rw [he']; nlinarith [mul_nonneg hC hB,
          mul_nonneg hb (Real.rpow_nonneg ha (q-1))]
  · have hab' : a+b ≤ 2*b := by linarith
    calc
      (a+b)^q ≤ (2*b)^q := Real.rpow_le_rpow (by linarith) hab' (by linarith)
      _ = (2:ℝ)^q*b^q := Real.mul_rpow (by norm_num) hb
      _ ≤ _ := by
        nlinarith [Real.rpow_nonneg ha q, mul_nonneg
          (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) q)
          (mul_nonneg hb (Real.rpow_nonneg ha (q-1)))]

#print axioms increment

/-- Algebraic absorption after summation of the independent increments.
The mixed term is the one obtained by Hölder's inequality. -/
theorem absorb (q A B C M : ℝ) (hq : 1 < q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 < C) (hM : 0 ≤ M)
    (h : M ≤ C*(A*M^((q-1)/q)+B)) :
    M ≤ (2*C)^q*A^q+2*C*B := by
  by_cases hsmall : M ≤ 2*C*B
  · exact hsmall.trans (le_add_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hA _)))
  · have hM' : 0 < M := lt_of_le_of_lt (by positivity) (lt_of_not_ge hsmall)
    have hq' : 0 < q := by linarith
    have hmixed : M ≤ (2*C)*A*M^((q-1)/q) := by linarith
    have hr : 0 < M^((q-1)/q) := Real.rpow_pos_of_pos hM' _
    have hroot : M^(1/q) ≤ 2*C*A := by
      apply (mul_le_mul_right hr).mp
      rw [← Real.rpow_add hM',show 1/q+(q-1)/q = 1 by field_simp,Real.rpow_one]
      exact hmixed
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hM _) hroot hq'.le
    rw [← Real.rpow_mul hM,show 1/q*q=1 by field_simp,Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ 2*C) hA] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))

#print axioms absorb

end RosIndependentMomentCore

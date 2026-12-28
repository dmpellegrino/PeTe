import RosWeightedFrameSubgaussian
open Finset
namespace RosWeighted
noncomputable section

theorem frame_exp_le_one_add_mul_exp (x : ℝ) : Real.exp x ≤ 1+x*Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

theorem frame_polynomial_exp_square (p : ℝ) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, |z|^p ≤ C*Real.exp (z^2/16) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (p/2)
  let C := (16:ℝ)^n*(n.factorial:ℝ)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast Nat.factorial_pos n)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro z
  by_cases hz : |z| ≤ 1
  · calc
      _ ≤ 1 := by simpa using Real.rpow_le_rpow (abs_nonneg z) hz hp
      _ ≤ _ := one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (by positivity))
  · have hh : |z|^p ≤ |z|^(2*(n:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [show 2*(n:ℝ) = ((2*n:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast,pow_mul,sq_abs] at hh
    have hf : 0 < (n.factorial:ℝ) := by positivity
    have h := Real.pow_div_factorial_le_exp (z^2/16) (by positivity) n
    have h' := (div_le_iff₀ hf).mp h
    rw [div_pow] at h'
    have h'' := (div_le_iff₀ (by positivity : 0 < (16:ℝ)^n)).mp h'
    exact hh.trans (h''.trans_eq (by dsimp [C]; ring))

/-- With the truncation height L and inverse temperature L^(2/p-1)/16,
positive exponential moments have a linear-in-temperature bound. -/
theorem frame_truncated_mgf (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (k : ℕ) (u : Fin k → ℝ),
      (∑ i, (u i)^2 ≤ 1) →
      finiteMean (fun ε => Real.exp (L^(2/p-1)/16 * min (|RosKh.S u ε|^p) L)) ≤
        Real.exp (C*(L^(2/p-1)/16)) := by
  obtain ⟨D,hD,hd⟩ := frame_polynomial_exp_square p (by linarith)
  refine ⟨2*D,by positivity,?_⟩
  intro L hL k u hu
  let t := L^(2/p-1)/16
  have ht : 0 < t := by dsimp [t]; positivity
  have hpoint (z : ℝ) : t * min (|z|^p) L ≤ z^2/16 := by
    have hL0 : 0 < L := by linarith
    have hq : 0 < 2/p := by positivity
    have hq1 : 2/p ≤ 1 := (div_le_one (by linarith)).2 hp.le
    let y := min (|z|^p) L
    have hy0 : 0 ≤ y := le_min (Real.rpow_nonneg (abs_nonneg _) _) hL0.le
    have hyL : y ≤ L := min_le_right _ _
    have hyy : y^(2/p) ≤ z^2 := by
      have h := Real.rpow_le_rpow hy0 (min_le_left (|z|^p) L) hq.le
      rw [← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ (by linarith : p ≠ 0),Real.rpow_two,sq_abs] at h
      exact h
    by_cases hy : y = 0
    · change t*y ≤ _
      rw [hy,mul_zero]; positivity
    · have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
      have hpow := Real.rpow_le_rpow_of_nonpos hypos hyL (show 2/p-1 ≤ 0 by linarith)
      have hmul := mul_le_mul_of_nonneg_right hpow hy0
      rw [← Real.rpow_add_one hy,show 2/p-1+1=2/p by ring] at hmul
      change t*y ≤ _
      dsimp [t]
      linarith [hmul, hyy]
  have hterm (ε : Fin k → Bool) :
      Real.exp (t * min (|RosKh.S u ε|^p) L) ≤ 1+t*D*Real.exp ((RosKh.S u ε)^2/8) := by
    let z := RosKh.S u ε
    let y := min (|z|^p) L
    have hy : 0 ≤ y := le_min (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)
    have he := Real.exp_le_exp.mpr (hpoint z)
    -- first apply polynomial and exponential bounds separately
    have hb : y * Real.exp (t*y) ≤ D*Real.exp (z^2/8) := by
      calc
        _ ≤ |z|^p * Real.exp (z^2/16) := mul_le_mul (min_le_left _ _) he (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
        _ ≤ (D*Real.exp (z^2/16))*Real.exp (z^2/16) := mul_le_mul_of_nonneg_right (hd z) (Real.exp_pos _).le
        _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
    exact (frame_exp_le_one_add_mul_exp (t*y)).trans (by nlinarith [mul_le_mul_of_nonneg_left hb ht.le])
  have hc : 0 < (Fintype.card (Fin k → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum := div_le_div_of_nonneg_right (sum_le_sum (s := univ) (fun ε _ => hterm ε)) hc.le
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,mul_one,add_div,div_self hc.ne',mul_div_assoc] at hsum
  have hExp := frame_sign_exp_square u hu
  unfold finiteMean at hExp ⊢
  change _ ≤ Real.exp ((2*D)*t)
  refine hsum.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hExp (by positivity : 0 ≤ t*D)) 1).trans ?_)
  linarith [Real.add_one_le_exp ((2*D)*t)]

#print axioms frame_polynomial_exp_square
#print axioms frame_truncated_mgf
end
end RosWeighted

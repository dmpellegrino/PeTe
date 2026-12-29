import UpperRatioD
namespace TypicalBH
open Real Finset

theorem ratioScaleD {m n : ℕ} (hm : 0 < m) (a : VecD m n) {c : ℝ} (hc : 0 < c) :
    realRatioD (c • a) = realRatioD a := by
  have hs : realSupD (c • a) = c * realSupD a := by
    unfold realSupD
    rw [Real.mul_iSup_of_nonneg hc.le]
    apply iSup_congr
    intro x
    have hp : realPolyD (c • a) x = c * realPolyD a x := by
      simp only [realPolyD, PiLp.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
    rw [hp, abs_mul, abs_of_pos hc]
  let q := 2*(m:ℝ)/(m+1)
  have hq : 0 < q := by unfold q; positivity
  unfold realRatioD
  dsimp only
  rw [hs]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _)]
  rw [← mul_sum, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
    show q*(1/q) = 1 by field_simp, Real.rpow_one, mul_div_mul_left _ _ hc.ne']

#print axioms ratioScaleD
end TypicalBH

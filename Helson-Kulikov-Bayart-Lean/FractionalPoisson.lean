import PolynomialKernel
noncomputable section
namespace Helson
open MeasureTheory Real Set intervalIntegral
variable {s p K : ℝ}

theorem poisson_inverse_sq (hs : 0 < s) (hu : s ≤ 1) {t : ℝ}
    (ht : 0 < t) (hb : t ≤ π) :
    poissonDensity s t ≤ 16*s / t^2 := by
  have h := chord_lower (t := t) (by rwa [abs_of_pos ht])
  rw [chord_sq] at h
  have hc := (poisson_chord hs hu t).trans (div_le_self (by positivity) (by linarith [pi_gt_three]))
  rw [le_div_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_right h (poisson_positive hs t).le]

def fracGap (p K t : ℝ) := min 1 ((K*‖(1:ℂ)-Complex.exp (t*Complex.I)‖)^p)

theorem frac_inner (hs : 0 < s) (hu : s ≤ 1) (hp : 1 < p) (hk : 1 ≤ K)
    (hi : IntervalIntegrable (fun t => fracGap p K t * poissonDensity s t) volume 0 (1/K)) :
    (∫ t in (0:ℝ)..1/K, fracGap p K t * poissonDensity s t) ≤ 16*s*K/(p-1) := by
  have hK : 0 < K := by linarith
  have hk1 : 1/K ≤ π := (div_le_self zero_le_one hk).trans (by linarith [pi_gt_three])
  have hq : -1 < p-2 := by linarith
  refine (integral_mono_on_of_le_Ioo (show (0:ℝ) ≤ 1/K by positivity) hi
    ((intervalIntegrable_rpow' hq).const_mul (16*s*K^p)) ?_).trans_eq ?_
  · intro t ht
    have h := poisson_inverse_sq hs hu ht.1 (ht.2.le.trans hk1)
    have ht0 := ht.1
    have hc : ‖(1:ℂ)-Complex.exp (t*Complex.I)‖ ≤ t := by
      rw [norm_sub_rev]
      have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
      have h2 := chord_sq t
      nlinarith
    have he : fracGap p K t ≤ K^p*t^p := by
      rw [← Real.mul_rpow hK.le ht0.le]
      exact (min_le_right _ _).trans (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hc hK.le) (by linarith))
    refine (mul_le_mul he h (poisson_positive hs t).le (by positivity)).trans_eq ?_
    rw [Real.rpow_sub ht0,Real.rpow_two]
    ring
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hq),
      show p-2+1 = p-1 by ring,Real.zero_rpow (by linarith : p-1 ≠ 0),sub_zero,
      one_div,Real.inv_rpow hK.le,Real.rpow_sub hK,Real.rpow_one]
    have hkp := Real.rpow_pos_of_pos hK p
    have hx : 0 < p-1 := by linarith
    field_simp <;> ring

theorem frac_outer (hs : 0 < s) (hu : s ≤ 1) (hk : 1 ≤ K)
    (hi : IntervalIntegrable (fun t => fracGap p K t * poissonDensity s t) volume (1/K) π) :
    (∫ t in 1/K..π, fracGap p K t * poissonDensity s t) ≤ 16*s*K := by
  have hK : 0 < K := by linarith
  have hk1 : 1/K ≤ π := (div_le_self zero_le_one hk).trans (by linarith [pi_gt_three])
  have h0 : (0:ℝ) ∉ Set.uIcc (1/K) π :=
    fun h => (not_le.mpr (lt_min (by positivity) pi_pos)) h.1
  refine (integral_mono_on_of_le_Ioo hk1 hi
    ((intervalIntegrable_rpow (r := (-2:ℝ)) (Or.inr h0)).const_mul (16*s)) ?_).trans ?_
  · intro t ht
    have ht0 := lt_trans (show 0 < 1/K by positivity) ht.1
    have h := poisson_inverse_sq hs hu ht0 ht.2.le
    rw [Real.rpow_neg ht0.le,Real.rpow_two,← div_eq_mul_inv]
    exact (mul_le_of_le_one_left (poisson_positive hs t).le (min_le_left _ _)).trans h
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by norm_num,h0⟩),
      show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg pi_pos.le,Real.rpow_one,
      Real.rpow_neg (by positivity),Real.rpow_one,one_div,inv_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_neg,div_one]
    linarith [inv_pos.mpr pi_pos]

theorem fractional_poisson (hs : 0 < s) (hu : s ≤ 1) (hp : 1 < p) (hb : p ≤ 2)
    (hk : 1 ≤ K) :
    (∫ t, min 1 ((K*‖(1:ℂ)-Complex.exp (t*Complex.I)‖)^p) ∂angleMeasure s) ≤
      64*s*K/(p-1) := by
  let f := fun t => fracGap p K t * poissonDensity s t
  have cf : Continuous f := by
    apply Continuous.mul _ (poisson_cont hs)
    unfold fracGap
    exact continuous_const.min (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by linarith)))
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := cf.intervalIntegrable _ _
  have he (t : ℝ) : f (-t) = f t := by
    have h : ‖(1:ℂ)-Complex.exp (((-t : ℝ) : ℂ)*Complex.I)‖ = ‖(1:ℂ)-Complex.exp (t*Complex.I)‖ := by
      rw [norm_sub_rev,norm_sub_rev (1:ℂ)]
      have e := chord_sq (-t)
      rw [cos_neg,← chord_sq t] at e
      nlinarith [norm_nonneg (Complex.exp (((-t : ℝ) : ℂ)*Complex.I)-1),
        norm_nonneg (Complex.exp (t*Complex.I)-1)]
    simp only [f,fracGap,h,poissonDensity,cos_neg]
  have hn : (∫ t in -π..0, f t) = ∫ t in (0:ℝ)..π, f t := by
    have e := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    simp only [he,neg_zero] at e
    exact e.symm
  rw [angle_formula hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (show -π ≤ π by linarith [pi_pos])]
  change (∫ t in -π..π, f t) ≤ _
  rw [← integral_add_adjacent_intervals (hi (-π) 0) (hi 0 π),hn,
    ← integral_add_adjacent_intervals (hi 0 (1/K)) (hi (1/K) π)]
  have h1 := frac_inner hs hu hp hk (hi 0 (1/K))
  have h2 := frac_outer (p := p) hs hu hk (hi (1/K) π)
  have hK : 0 < K := by linarith
  have h3 := le_div_self (show 0 ≤ 16*s*K by positivity) (show 0 < p-1 by linarith)
    (show p-1 ≤ 1 by linarith)
  unfold f
  rw [show 64*s*K/(p-1) = 4*(16*s*K/(p-1)) by ring]
  linarith only [h1,h2,h3]

#print axioms fractional_poisson
end Helson

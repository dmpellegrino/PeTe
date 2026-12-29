import SphereD
import RootD
import RealNormD
namespace TypicalBH
open Real
theorem ratioBoundD {m n : ℕ} [NeZero n] (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (a : VecD m n) (ha : 2*‖a‖^2 / ((full m n).card:ℝ) ≤ 2)
    (hs : r*√n < realSupD (√2 • a) / √((full m n).card:ℝ)) :
    realRatioD (√2 • a) ≤ (2/r)*√(exp 1 * (1/(m:ℝ)+1/(n:ℝ))) := by
  have hn : 0 < n := NeZero.pos _
  let N := ((full m n).card:ℝ)
  have hN : 0 < N := by unfold N; rw [← Fintype.card_coe]; positivity
  let b := √2 • a
  have hb : √(∑ i, (b i)^2) ≤ 2 * √N := by
    have h1 : ‖b‖^2 = 2*‖a‖^2 := by
      rw [show b = √2 • a from rfl, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        sq_sqrt (by norm_num)]
    have h2 : (∑ i, (b i)^2) = ‖b‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [h2, h1, sqrt_le_iff, mul_pow, sq_sqrt hN.le]
    exact ⟨by positivity, by linarith [(div_le_iff₀ hN).mp ha]⟩
  have hden : r*√n*√N < realSupD b := (lt_div_iff₀ (sqrt_pos.mpr hN)).mp hs
  have hp : 0 < realSupD b := lt_trans (by positivity) hden
  have h := realNormD hm (fun i => b i)
  rw [Fintype.card_coe] at h
  let K := N^(1/(2*(m:ℝ)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rootBoundD hm hn) (by positivity : 0 ≤ 2/r))
  change realRatioD b ≤ (2/r)*(K/√n)
  unfold realRatioD
  rw [div_le_iff₀ hp]
  refine h.trans ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ K)).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hden.le (by unfold K; positivity))
  have hn' : 0 < √(n:ℝ) := by positivity
  field_simp
#print axioms ratioBoundD
end TypicalBH

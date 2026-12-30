import SliceWeight
import PolySlice

noncomputable section
namespace Helson
open scoped ComplexConjugate
variable {n : ℕ} {p κ : ℝ}

def sliceFactor (p κ : ℝ) (w z : ℂ) : ℂ :=
  (((1-‖w‖^2)^(p/κ) : ℝ) : ℂ) * (1+conj w*z)^((-(2*(p/κ)) : ℝ) : ℂ)

def analyticSlice (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (w z : ℂ)
    (y : Fin n → ℂ) : ℂ :=
  sliceFactor p κ w z * MvPolynomial.eval (Function.update y j (phi w z)) P

theorem sliceFactor_diff (p κ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (sliceFactor p κ w) (Metric.closedBall 0 1) := by
  unfold sliceFactor
  apply (differentiableOn_const _).mul
  apply (show DifferentiableOn ℂ (fun z : ℂ => 1+conj w*z) (Metric.closedBall 0 1) by
    fun_prop).cpow_const
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_mul, RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw

theorem sliceFactor_norm (p κ : ℝ) {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) :
    ‖sliceFactor p κ w z‖ = (jac w z)^(p/κ) := by
  have hw' : 0 ≤ 1-‖w‖^2 := by nlinarith [norm_nonneg w]
  rw [sliceFactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hw' _),
    Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _), Real.rpow_mul (norm_nonneg _),
    Real.rpow_two, jac, Real.div_rpow hw' (sq_nonneg _), ← div_eq_mul_inv]

theorem analyticSlice_power (_hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) (hz : ‖z‖ ≤ 1) (y : Fin n → ℂ) :
    ‖analyticSlice p κ P j w z y‖^κ = (sliceWeight p κ P j w z y)^2 := by
  have hpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x^(r/2))^2 = x^r := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hj := (jac_pos hw hz).le
  rw [analyticSlice, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    sliceFactor_norm p κ hw, ← Real.rpow_mul hj, div_mul_cancel₀ p (by linarith : κ ≠ 0),
    sliceWeight, mul_pow, hpow hj, hpow (norm_nonneg _)]

theorem analyticSlice_diff (_hp : 1 < p) (_hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) (y : Fin n → ℂ) :
    DifferentiableOn ℂ (fun z => analyticSlice p κ P j w z y) (Metric.closedBall 0 1) := by
  obtain ⟨Q,hQ⟩ := exists_slice P j y
  unfold analyticSlice
  simp_rw [hQ]
  apply (sliceFactor_diff p κ hw).mul
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  exact ((Q.differentiableAt (𝕜 := ℂ) (x := phi w z)).comp z
    (phi_deriv hw hz).differentiableAt).differentiableWithinAt

theorem analyticSlice_cont (_hp : 1 < p) (_hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (Function.uncurry (analyticSlice p κ P j w))
      ((Metric.closedBall 0 1) ×ˢ (Set.univ : Set (Fin n → ℂ))) := by
  apply ContinuousOn.mul
    ((sliceFactor_diff p κ hw).continuousOn.comp continuous_fst.continuousOn
      (fun _ hx => hx.1))
  intro x hx
  have hz : ‖x.1‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx.1
  have hc : ContinuousAt (fun v : ℂ × (Fin n → ℂ) => phi w v.1) x :=
    (phi_deriv hw hz).continuousAt.comp continuous_fst.continuousAt
  have hu : ContinuousAt (fun v : ℂ × (Fin n → ℂ) =>
      Function.update v.2 j (phi w v.1)) x := continuous_snd.continuousAt.update j hc
  exact (P.continuous_eval.continuousAt.comp hu).continuousWithinAt

#print axioms sliceFactor_diff
#print axioms sliceFactor_norm
#print axioms analyticSlice_power
#print axioms analyticSlice_diff
#print axioms analyticSlice_cont
end Helson

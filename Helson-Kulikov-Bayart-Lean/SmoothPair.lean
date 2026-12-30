import SmoothMarginal

noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate

def smoothPair (κ ρ : ℝ) (a b : ℂ) :=
  (((‖a‖^2+ρ)^((κ-2)/2) : ℝ) : ℂ) * (conj a * b + ρ)

theorem smoothPair_self (κ : ℝ) {ρ : ℝ} (hr : 0 < ρ) (a : ℂ) :
    smoothPair κ ρ a a = (((‖a‖^2+ρ)^(κ/2) : ℝ) : ℂ) := by
  rw [smoothPair, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, ← Real.rpow_add_one (by positivity : ‖a‖^2+ρ ≠ 0),
    show (κ-2)/2+1 = κ/2 by ring]

theorem smoothPair_bound (κ : ℝ) {ρ : ℝ} (hr : 0 < ρ) (a b : ℂ) :
    ‖smoothPair κ ρ a b‖ ≤ (‖a‖^2+ρ)^((κ-1)/2) * (‖b‖^2+ρ)^(1/2 : ℝ) := by
  have hA : 0 < ‖a‖^2+ρ := by positivity
  have hB : 0 < ‖b‖^2+ρ := by positivity
  have hc : ‖conj a*b+(ρ:ℂ)‖ ≤ (‖a‖^2+ρ)^(1/2 : ℝ) * (‖b‖^2+ρ)^(1/2 : ℝ) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hA.le]
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    linarith only [mul_nonneg hr.le (sq_nonneg (‖a‖-‖b‖))]
  rw [smoothPair, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hA.le _)]
  apply (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hA.le _)).trans
  rw [← mul_assoc, ← Real.rpow_add hA, show (κ-2)/2+1/2 = (κ-1)/2 by ring]

theorem smoothPair_integral {n : ℕ} {p κ ρ : ℝ} (hp : 1 < p) (hk : 1 < κ) (hr : 0 < ρ)
    (f g : (Fin n → ℂ) → ℂ) (cf : Continuous f) (cg : Continuous g) :
    ‖∫ y, smoothPair κ ρ (f y) (g y) ∂bergmanLaw n p‖^κ ≤
      (∫ y, (‖f y‖^2+ρ)^(κ/2) ∂bergmanLaw n p)^(κ-1) *
      ∫ y, (‖g y‖^2+ρ)^(κ/2) ∂bergmanLaw n p := by
  let A := fun y => (‖f y‖^2+ρ)^((κ-1)/2)
  let B := fun y => (‖g y‖^2+ρ)^(1/2 : ℝ)
  let μ := bergmanLaw n p
  have hnA (y) : 0 ≤ A y := Real.rpow_nonneg (by positivity) _
  have hnB (y) : 0 ≤ B y := Real.rpow_nonneg (by positivity) _
  have cA : Continuous A := ((cf.norm.pow 2).add continuous_const).rpow_const
    fun _ => Or.inr (by linarith)
  have cB : Continuous B := ((cg.norm.pow 2).add continuous_const).rpow_const
    fun _ => Or.inr (by norm_num)
  have mem (v : (Fin n → ℂ) → ℝ) (cv : Continuous v) {a : ℝ} (ha : 0 < a) :
      MemLp v (ENNReal.ofReal a) μ := by
    rw [← integrable_norm_rpow_iff cv.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha.le]
    exact joint_cont_integrable hp (cv.norm.rpow_const fun _ => Or.inr ha.le)
  have hc := Real.HolderConjugate.conjExponent hk
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc.symm
    (Filter.Eventually.of_forall hnA) (Filter.Eventually.of_forall hnB)
    (mem _ cA hc.symm.pos) (mem _ cB hc.pos)
  have hb : ‖∫ y, smoothPair κ ρ (f y) (g y) ∂μ‖ ≤ ∫ y, A y * B y ∂μ := by
    apply norm_integral_le_of_norm_le (joint_cont_integrable hp (cA.mul cB))
    exact Filter.Eventually.of_forall fun _ => smoothPair_bound κ hr _ _
  have hA (y) : A y ^ Real.conjExponent κ = (‖f y‖^2+ρ)^(κ/2) := by
    unfold A
    rw [← Real.rpow_mul (by positivity), div_mul_eq_mul_div, hc.sub_one_mul_conj]
  have hB (y) : B y ^ κ = (‖g y‖^2+ρ)^(κ/2) := by
    unfold B
    rw [← Real.rpow_mul (by positivity), show 1/2 * κ = κ/2 by ring]
  have h := Real.rpow_le_rpow (norm_nonneg _) (hb.trans hh) hc.nonneg
  have hna : 0 ≤ ∫ y, A y ^ Real.conjExponent κ ∂μ :=
    integral_nonneg fun y => Real.rpow_nonneg (hnA y) _
  have hnb : 0 ≤ ∫ y, B y ^ κ ∂μ := integral_nonneg fun y => Real.rpow_nonneg (hnB y) _
  rw [Real.mul_rpow (Real.rpow_nonneg hna _) (Real.rpow_nonneg hnb _),
    ← Real.rpow_mul hna, ← Real.rpow_mul hnb, one_div_mul_cancel hc.ne_zero,
    Real.rpow_one, one_div_mul_eq_div, hc.div_conj_eq_sub_one] at h
  simp_rw [hA, hB] at h
  exact h

#print axioms smoothPair_self
#print axioms smoothPair_bound
#print axioms smoothPair_integral
end Helson

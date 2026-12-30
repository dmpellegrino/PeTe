import Helson

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real ComplexConjugate

theorem poisson_boundary (r t : ℝ) :
    let u := Complex.exp (t * Complex.I)
    (u-r) * (1-r*u) = u * (((1-r)^2 + 2*r*(1-Real.cos t) : ℝ) : ℂ) := by
  intro u
  have hc : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [u]
  have he : u + conj u = 2 * (Real.cos t : ℂ) := by
    rw [Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp only [u, Complex.exp_ofReal_mul_I_re]
  calc
    _ = u * (1 + (r:ℂ)^2 - r*(u+conj u)) := by linear_combination (r:ℂ) * hc
    _ = _ := by rw [he]; push_cast; ring

theorem poisson_cauchy_factor {s : ℝ} (hs : 0 < s) (t : ℝ) (b : ℂ) :
    let u := Complex.exp (t * Complex.I)
    let r : ℂ := Real.exp (-s)
    u*Complex.I * ((u-r)⁻¹ * ((1-r^2)/(1-r*u) * b)) =
      (2*π*Complex.I) * ((poissonDensity s t : ℂ) * b) := by
  let a := Real.exp (-s)
  let d := (1-a)^2 + 2*a*(1-Real.cos t)
  have ha : 0 < a := Real.exp_pos _
  have hu : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hd : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (poisson_den_pos ha hu t).ne'
  intro u r
  have hu' : u ≠ 0 := Complex.exp_ne_zero _
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpd : (poissonDensity s t : ℂ) = (1-r^2)/(2*π*d) := by
    change (((1-a^2)/(2*π*d) : ℝ) : ℂ) = _
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have he : (u-r) * (1-r*u) = u * (d:ℂ) := poisson_boundary a t
  rw [hpd, div_eq_mul_inv (1-r^2) (1-r*u),
    show (u-r)⁻¹ * ((1-r^2)*(1-r*u)⁻¹ * b) =
      ((u-r)*(1-r*u))⁻¹ * ((1-r^2)*b) by rw [mul_inv]; ring, he]
  field_simp
  ring

theorem angle_period {s : ℝ} (hs : 0 < s) (F : ℂ → ℂ) :
    (∫ t, F (Complex.exp (t * Complex.I)) ∂angleMeasure s) =
      ∫ t in (0:ℝ)..2*π, (poissonDensity s t : ℂ) * F (Complex.exp (t * Complex.I)) := by
  let f := fun t : ℝ => (poissonDensity s t : ℂ) * F (Complex.exp (t * Complex.I))
  have hf : Function.Periodic f (2*π) := by
    intro t
    have he : Complex.exp (((t+2*π : ℝ) : ℂ) * Complex.I) = Complex.exp (t*Complex.I) := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact Complex.exp_mul_I_periodic _
    unfold f poissonDensity
    rw [Real.cos_add_two_pi, he]
  have h := hf.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add] at h
  unfold angleMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (poisson_cont hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (poisson_positive hs _).le, Complex.real_smul]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show -π ≤ π by linarith [Real.pi_pos])]
  exact h

theorem poisson_reproduce {s : ℝ} (hs : 0 < s) (F : ℂ → ℂ)
    (df : DiffContOnCl ℂ F (Metric.ball 0 1)) :
    (∫ t, F (Complex.exp (t * Complex.I)) ∂angleMeasure s) = F (Real.exp (-s) : ℂ) := by
  let r : ℂ := Real.exp (-s)
  have hr : ‖r‖ < 1 := by
    rw [show r = (Real.exp (-s) : ℂ) by rfl, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hd (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : 1-r*z ≠ 0 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have ha : ‖r*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hr
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at ha
    exact lt_irrefl _ ha
  let c := fun z : ℂ => (1-r^2)/(1-r*z)
  have dc : DifferentiableOn ℂ c (Metric.closedBall 0 1) :=
    (differentiableOn_const _).div (by fun_prop) hd
  have hc : DiffContOnCl ℂ (fun z : ℂ => c z * F z) (Metric.ball 0 1) :=
    (dc.diffContOnCl_ball (Set.Subset.refl _)).smul df
  have h := hc.circleIntegral_sub_inv_smul (w := r)
    (by rwa [Metric.mem_ball, dist_zero_right])
  have hcr : c r = 1 := by
    unfold c
    rw [sq]
    exact div_self (hd r (by rw [Metric.mem_closedBall, dist_zero_right]; exact hr.le))
  have he (t : ℝ) : deriv (circleMap 0 1) t • ((circleMap 0 1 t - r)⁻¹ •
      (c (circleMap 0 1 t) * F (circleMap 0 1 t))) =
      (2*π*Complex.I) * ((poissonDensity s t : ℂ) * F (Complex.exp (t * Complex.I))) := by
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul,
      show circleMap 0 1 t = Complex.exp (t * Complex.I) by simp [circleMap]]
    exact poisson_cauchy_factor hs t _
  rw [circleIntegral, hcr, one_mul, smul_eq_mul] at h
  simp_rw [he] at h
  rw [intervalIntegral.integral_const_mul] at h
  rw [angle_period hs]
  exact mul_left_cancel₀ (by simp [Complex.I_ne_zero, Real.pi_ne_zero] :
    (2*π*Complex.I : ℂ) ≠ 0) h

#print axioms poisson_boundary
#print axioms poisson_cauchy_factor
#print axioms angle_period
#print axioms poisson_reproduce
end Helson

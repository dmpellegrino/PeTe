import Slope63
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ r : ℝ}

def integrand63 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :=
  (ent (polynomialDensity κ P y) (∏ j, diskV p (y j)) +
    polynomialDensity κ P y*(n*(p/(p-1))) +
    (powerDual κ (eval y P)*eval y (weightedOp62 p P)).re/2)/p

theorem integrand_int63 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    Integrable (integrand63 p κ P) (bergmanLaw n p) ∧
    (∫ y, integrand63 p κ P y ∂bergmanLaw n p) =
      massSlope63 p κ P (∫ y, polynomialDensity κ P y ∂bergmanLaw n p) := by
  have he := joint_ent_integrable hp (polynomial_cont hk P) (polynomial_nonneg κ P)
  have hq := joint_cont_integrable hp (polynomial_cont hk P)
  have hm := hq.mul_const ((n:ℝ)*(p/(p-1)))
  have hd := dual_eval_integrable hp hk P.continuous_eval (weightedOp62 p P).continuous_eval
  have h := hd.re.div_const (2:ℝ)
  refine ⟨((he.add hm).add h).div_const p,?_⟩
  unfold integrand63 massSlope63 weightedPair62 rawEnt63
  rw [integral_div]
  refine congrArg (fun u : ℝ => u / p) ?_
  refine (integral_add (he.add hm) h).trans ?_
  rw [integral_add' he hm,integral_mul_const,integral_div]
  exact congrArg (fun v : ℝ => _ + v/2) (integral_re hd)

theorem point_identity63 {u v : ℂ} {V A : ℝ} (hp : 1 < p) (hr : 1 ≤ r)
    (hv : 0 < V) (n : ℕ) :
    A * (n/(p-1)+log V/p)*‖u‖^(r*p) +
    A*(r*‖u‖^(r*p)*log ‖u‖ + (r*p)*(powerDual (r*p) u *
      (((1/(2*r*p^2):ℝ):ℂ)*v)).re) =
    A*((ent (‖u‖^(r*p)) V + ‖u‖^(r*p)*(n*(p/(p-1))) +
      (powerDual (r*p) u*v).re/2)/p) := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  rw [mul_left_comm (powerDual _ _),Complex.re_ofReal_mul]
  have e : ent (‖u‖^(r*p)) V = ‖u‖^(r*p) * (r*p*log ‖u‖ + log V) := by
    by_cases h : u = 0
    · simp [h,ent,zero_rpow (mul_pos hr0 hp0).ne']
    rw [ent,log_mul (rpow_pos_of_pos (norm_pos_iff.mpr h) _).ne' hv.ne',
      log_rpow (norm_pos_iff.mpr h)]
  rw [e]
  have ht := sub_pos.mpr hp
  field_simp
  ring
end Helson

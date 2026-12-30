import SliceBound65
noncomputable section
namespace Helson
open MvPolynomial Real MeasureTheory AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}

def point67 (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :=
  Function.update (fun i => unit64 (x i)) j ((↑(√t):ℂ)*unit64 (x j))

def cross67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :=
  (conj (eval (point67 j t x) P) * (point67 j t x j * eval (point67 j t x) (pderiv j P))).re

def flux67 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (j : Fin n) (t : ℝ) :=
  ∫ x, 2*r * (radialNorm65 P j t x + ρ)^(r/2-1) * cross67 P j t x ∂Measure.pi (fun _ => haarAddCircle)

theorem point_cont67 (j : Fin n) : Continuous (point67 j).uncurry := by
  have u : Continuous unit64 := (fourier 1).continuous
  exact (continuous_pi (fun i => u.comp ((continuous_apply i).comp continuous_snd))).update j
    ((Complex.continuous_ofReal.comp (continuous_sqrt.comp continuous_fst)).mul
      (u.comp ((continuous_apply j).comp continuous_snd)))

theorem radial_cont67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    Continuous (radialNorm65 P j).uncurry :=
  (P.continuous_eval.comp (point_cont67 j)).norm.pow 2

theorem cross_cont67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    Continuous (cross67 P j).uncurry :=
  Complex.continuous_re.comp ((Complex.continuous_conj.comp (P.continuous_eval.comp
    (point_cont67 j))).mul (((continuous_apply j).comp (point_cont67 j)).mul
      ((pderiv j P).continuous_eval.comp (point_cont67 j))))

theorem point_deriv67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (x : Fin n → UnitAddCircle)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => eval (point67 j s x) P)
      (((2*t : ℝ)⁻¹ : ℝ) * (point67 j t x j * eval (point67 j t x) (pderiv j P))) t := by
  have hv (k : Fin n) : HasDerivAt (fun s => point67 j s x k)
      (((2*t : ℝ)⁻¹ : ℝ) * (point67 j t x j * eval (point67 j t x) (pderiv j (X k)))) t := by
    by_cases h : k = j
    · subst k
      simp only [point67,Function.update_self,pderiv_X_self,map_one,mul_one]
      convert ((hasDerivAt_id' t).sqrt ht.ne').ofReal_comp.mul_const (unit64 (x j)) using 1
      have hs := Real.sqrt_pos.mpr ht
      rw [← mul_assoc,← Complex.ofReal_mul]
      congr 2
      field_simp
      nlinarith [Real.sq_sqrt ht.le]
    · simp only [point67,Function.update_of_ne h,pderiv_X,Pi.single_eq_of_ne h,map_zero,mul_zero]
      exact hasDerivAt_const _ _
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C,pderiv_C,map_zero,mul_zero]; exact hasDerivAt_const _ _
  | add P Q hP hQ =>
    simp only [map_add,mul_add]
    exact hP.add hQ
  | mul_X P k hP =>
    simp only [pderiv_mul,map_add,map_mul,eval_X]
    convert hP.mul (hv k) using 1
    ring

theorem radial_deriv67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (x : Fin n → UnitAddCircle)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => radialNorm65 P j s x) (cross67 P j t x / t) t := by
  convert (point_deriv67 P j x ht).norm_sq using 1
  rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply',mul_left_comm (conj _)]
  change _ = 2 * (((((2*t : ℝ)⁻¹ : ℝ) : ℂ) * (conj (eval (point67 j t x) P) * (point67 j t x j * eval (point67 j t x) (pderiv j P)))).re)
  rw [Complex.re_ofReal_mul]
  unfold cross67
  field_simp
  ring

theorem mean67 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (j : Fin n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (meanPower (Measure.pi (fun _ => haarAddCircle)) r ρ (radialNorm65 P j))
      (flux67 P r ρ j t / (4*t)) t := by
  let D := fun s x => cross67 P j s x / s
  have c : ContinuousOn D.uncurry (Metric.closedBall t (t/2) ×ˢ Set.univ) := by
    apply (cross_cont67 P j).continuousOn.div continuous_fst.continuousOn
    intro y hy
    have h := hy.1
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at h
    change y.1 ≠ 0
    linarith
  have d := radial_derivative (μ := Measure.pi (fun _ => haarAddCircle))
    (radialNorm65 P j) D (r/2) ρ t (t/2) hρ (by positivity) (radial_cont67 P j)
    (fun _ _ => sq_nonneg _) c (by
      intro x s hs
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
      exact radial_deriv67 P j x (by linarith))
  unfold flux67
  rw [← integral_div]
  convert d using 1
  apply integral_congr_ae
  filter_upwards with x
  unfold D
  ring

#print axioms mean67
end Helson

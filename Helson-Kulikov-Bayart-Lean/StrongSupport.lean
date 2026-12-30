import EscapeRemainder
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p κ : ℝ} {n : ℕ} {w : ℂ}

theorem power_cross (hp : 1 < p) (hk : 1 < κ)
    {f g : (Fin n → ℂ) → ℂ} (cf : Continuous f) (cg : Continuous g) :
    (∫ y, powerDual κ (f y)*g y ∂bergmanLaw n p).re ≤
      (∫ y, ‖f y‖^κ ∂bergmanLaw n p)^(1-1/κ) * (∫ y, ‖g y‖^κ ∂bergmanLaw n p)^(1/κ) := by
  let D := fun y => powerDual κ (f y)
  have md : Measurable D := (dual_bdd hp hk cf).1
  have hc := Real.HolderConjugate.conjExponent hk
  have he (y) : ‖D y‖ ^ Real.conjExponent κ = ‖f y‖ ^ κ := by
    rw [show D y = powerDual κ (f y) by rfl,powerDual_norm hk,
      ← Real.rpow_mul (norm_nonneg _), hc.sub_one_mul_conj]
  have hd : MemLp D (ENNReal.ofReal (Real.conjExponent κ)) (bergmanLaw n p) := by
    rw [← integrable_norm_rpow_iff md.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hc.symm.pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.symm.nonneg]
    simp_rw [he]
    exact joint_cont_integrable hp (cf.norm.rpow_const (fun _ => Or.inr hc.nonneg))
  have hg : MemLp g (ENNReal.ofReal κ) (bergmanLaw n p) := by
    rw [← integrable_norm_rpow_iff cg.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hc.pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.nonneg]
    exact joint_cont_integrable hp (cg.norm.rpow_const (fun _ => Or.inr hc.nonneg))
  have h := integral_mul_norm_le_Lp_mul_Lq hc.symm hd hg
  have hx : 1 / Real.conjExponent κ = 1-1/κ := by
    rw [one_div,one_div]; linarith [hc.inv_add_inv_eq_one]
  simp_rw [he,hx] at h
  refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
  change (∫ y, ‖D y * g y‖ ∂bergmanLaw n p) ≤ _
  simp_rw [norm_mul]
  exact h

theorem sharp_support (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (hw : ‖w‖ < 1) :
    let f := recentered p (polynomialMarginal p κ P j) w
    ∀ z : ℂ, ‖z‖ ≤ 1 → ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (Metric.closedBall 0 1) ∧
      (A z).re = f z ∧ ∀ x, ‖x‖ ≤ 1 → (A x).re ≤ f x ∧
        (A x).re ≤ κ*((f z)^(1-1/κ)*(f x)^(1/κ))+(1-κ)*f z := by
  let F := analyticSlice p κ P j w
  let f := recentered p (polynomialMarginal p κ P j) w
  have cf (x : ℂ) (_hx : ‖x‖ ≤ 1) : Continuous (F x) := by
    have he : Continuous (fun y : Fin n → ℂ => Function.update y j (phi w x)) :=
      (continuous_update j).comp (continuous_id.prodMk continuous_const)
    unfold F analyticSlice
    exact continuous_const.mul (P.continuous_eval.comp he)
  have val (x : ℂ) (hx : ‖x‖ ≤ 1) : (∫ y, ‖F x y‖^κ ∂bergmanLaw n p) = f x := by
    simp only [F, analyticSlice_power hp hk P j hw x hx, sliceWeight, square_slice p κ P j hw]
    rfl
  intro _ z hz
  let c := fun y => powerDual κ (F z y)
  let L := fun x => ∫ y, c y * F x y ∂bergmanLaw n p
  obtain ⟨mc, B, bc⟩ := dual_bdd hp hk (cf z hz)
  have dl : DifferentiableOn ℂ L (Metric.closedBall 0 1) :=
    analyticSlice_integral hp hk P j hw c mc bc
  let A := fun x => (κ:ℂ) * L x + (((1-κ)*f z : ℝ) : ℂ)
  have ha (x : ℂ) : (A x).re = κ * (L x).re + (1-κ) * f z := by
    simp [A, Complex.mul_re]
  refine ⟨A, ((differentiableOn_const _).mul dl).add (differentiableOn_const _), ?_, ?_⟩
  · have he : (L z).re = f z := by
      have h := integral_re (dual_eval_integrable hp hk (cf z hz) (cf z hz))
      change (∫ y, (powerDual κ (F z y) * F z y).re ∂bergmanLaw n p) = (L z).re at h
      simp only [powerDual_self hk, val z hz] at h
      exact h.symm
    rw [ha, he]
    change _ = f z
    ring
  · intro x hx
    have h := integral_support hp hk (cf z hz) (cf x hx)
    rw [val z hz, val x hx] at h
    rw [ha]
    have he := power_cross hp hk (cf z hz) (cf x hx)
    rw [val z hz,val x hx] at he
    exact ⟨h,add_le_add (mul_le_mul_of_nonneg_left he (by linarith)) le_rfl⟩


#print axioms sharp_support
end Helson

import ConcreteBudget
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {p κ : ℝ} {n : ℕ}

theorem integral_remainder (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    {f g : (Fin n → ℂ) → ℂ} (cf : Continuous f) (cg : Continuous g) :
    (κ-1)*(∫ y, ‖mazur κ (g y) - mazur κ (f y)‖^2 ∂bergmanLaw n p) ≤
      2*((∫ y, ‖g y‖^κ ∂bergmanLaw n p) -
        (κ*(∫ y, powerDual κ (f y)*g y ∂bergmanLaw n p).re +
          (1-κ)*(∫ y, ‖f y‖^κ ∂bergmanLaw n p))) := by
  have hD := dual_eval_integrable hp hk cf cg
  have hF := joint_cont_integrable hp (cf.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ)))
  have hG := joint_cont_integrable hp (cg.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ)))
  have hM := joint_cont_integrable hp ((((mazur_continuous hk).comp cg).sub
    ((mazur_continuous hk).comp cf)).norm.pow 2)
  have h := integral_mono (hM.const_mul (κ-1))
    ((hG.sub ((hD.re.const_mul κ).add (hF.const_mul (1-κ)))).const_mul 2)
    (by
      intro y
      change (κ-1)*‖mazur κ (g y) - mazur κ (f y)‖^2 ≤
        2*(‖g y‖^κ - (κ*(powerDual κ (f y)*g y).re + (1-κ)*‖f y‖^κ))
      have he := mazur_remainder hk hu (g y) (f y)
      rw [mul_sub (powerDual κ (f y)),Complex.sub_re,powerDual_self hk] at he
      linarith only [he])
  have hi : Integrable (fun y => κ * RCLike.re (powerDual κ (f y) * g y) +
      (1-κ)*‖f y‖^κ) (bergmanLaw n p) := (hD.re.const_mul κ).add (hF.const_mul (1-κ))
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_const_mul,integral_const_mul,integral_sub hG hi] at h
  rw [integral_add (hD.re.const_mul _) (hF.const_mul _), integral_const_mul,
    integral_const_mul, integral_re hD] at h
  exact h

theorem marginal_remainder (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) :
    let F := analyticSlice p κ P j w
    let f := recentered p (polynomialMarginal p κ P j) w
    (κ-1)*(∫ x, ∫ y, ‖mazur κ (F x y) - mazur κ (F 0 y)‖^2 ∂bergmanLaw n p ∂bergman p)
      ≤ 2*(1-f 0) := by
  intro F f
  have cf (x : ℂ) (_hx : ‖x‖ ≤ 1) : Continuous (F x) := by
    have he : Continuous (fun y : Fin n → ℂ => Function.update y j (phi w x)) :=
      (continuous_update j).comp (continuous_id.prodMk continuous_const)
    unfold F analyticSlice
    exact continuous_const.mul (P.continuous_eval.comp he)
  have val (x : ℂ) (hx : ‖x‖ ≤ 1) : (∫ y, ‖F x y‖^κ ∂bergmanLaw n p) = f x := by
    simp only [F, analyticSlice_power hp hk P j hw x hx, sliceWeight, square_slice p κ P j hw]
    rfl

  letI := bergman_probability hp
  have hz : ‖(0:ℂ)‖ ≤ 1 := by simp
  let c := fun y => powerDual κ (F 0 y)
  let L := fun x => ∫ y, c y * F x y ∂bergmanLaw n p
  obtain ⟨mc, B, bc⟩ := dual_bdd hp hk (cf 0 hz)
  have dl : DifferentiableOn ℂ L (Metric.closedBall 0 1) :=
    analyticSlice_integral hp hk P j hw c mc bc
  have he : (L 0).re = f 0 := by
    have h := integral_re (dual_eval_integrable hp hk (cf 0 hz) (cf 0 hz))
    change (∫ y, (powerDual κ (F 0 y) * F 0 y).re ∂bergmanLaw n p) = (L 0).re at h
    simp only [powerDual_self hk, val 0 hz] at h
    exact h.symm
  have hf : (∫ x, f x ∂bergman p) = 1 :=
    recentered_mass hp _ hw (poly_marginal_mass hp hk P hn j)
  have fi : Integrable f (bergman p) := by
    by_contra h
    rw [integral_undef h] at hf
    norm_num at hf
  have li : Integrable (fun x => (L x).re) (bergman p) :=
    (disk_cont_integrable hp dl.continuousOn).re
  have ai : Integrable (fun x => κ*(L x).re + (1-κ)*f 0) (bergman p) := (li.const_mul κ).add (integrable_const ((1-κ)*f 0))
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_ ((fi.sub ai).const_mul 2) ?_).trans_eq ?_
  · filter_upwards with x
    exact mul_nonneg (sub_nonneg.mpr hk.le) (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [disk_ae p] with x hx
    have h := integral_remainder hp hk hu (cf 0 hz) (cf x hx)
    rw [val x hx,val 0 hz] at h
    exact h
  · simp only [Pi.sub_apply]
    rw [integral_const_mul,integral_sub fi ai,hf]
    rw [integral_add (li.const_mul κ) (integrable_const _),integral_const_mul,
      disk_real_mean hp dl,he,integral_const]
    simp
    <;> ring


def sliceError (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (w : ℂ) :=
  let F := analyticSlice p κ P j w
  ∫ x, ∫ y, ‖mazur κ (F x y) - mazur κ (F 0 y)‖^2 ∂bergmanLaw n p ∂bergman p

theorem sum_slice_error (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {w : Fin n → ℂ} (hw : ∀ i, ‖w i‖ < 1)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    (p-1)*(∑ i, sliceError p κ P i (w i)) ≤
      10*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P) := by
  unfold marginalLoss
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hk := hp.trans_le hpk
  have hb := marginal_stability_by_levels hp hpk hu P hn i (hw i)
    (order_of_capacity disk_capacity hp hk hu P hn i) (hc i)
  have h := marginal_remainder hp hk hu P hn i (hw i)
  have hs : 0 ≤ sliceError p κ P i (w i) :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_right hpk 1) hs).trans (h.trans ?_)
  have he := (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  linarith only [he]

#print axioms marginal_remainder
#print axioms sum_slice_error
end Helson

import Bound63
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real Set Metric
open scoped Topology
variable {n : ℕ} {p κ : ℝ}

theorem disk_ball_pos63 (hp : 1 < p) {z : ℂ} (hz : ‖z‖ < 1) {r : ℝ} (hr : 0 < r) :
    0 < bergman p (ball z r) := by
  have hm : Measurable (fun u : ℂ => ENNReal.ofReal (radialWeight p (‖u‖^2))) :=
    ((weight_meas p).comp (by fun_prop : Measurable fun u : ℂ => ‖u‖^2)).ennreal_ofReal
  rw [bergman,pos_iff_ne_zero,Ne,withDensity_apply_eq_zero hm,diskArea_open,
    Measure.restrict_apply ((show MeasurableSet {x : ℂ | ENNReal.ofReal (radialWeight p (‖x‖^2)) ≠ 0} from
      (hm (measurableSet_singleton 0)).compl).inter isOpen_ball.measurableSet)]
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds (volume : Measure ℂ) (x := z)
  have h : ball (0:ℂ) 1 ∈ 𝓝 z := isOpen_ball.mem_nhds (by simpa [mem_ball] using hz)
  refine Filter.inter_mem (Filter.inter_mem ?_ (ball_mem_nhds z hr)) h
  filter_upwards [h] with x hx
  rw [mem_ball,dist_zero_right] at hx
  have hb : 0 < 1-‖x‖^2 := by nlinarith [norm_nonneg x]
  exact (ENNReal.ofReal_pos.mpr (mul_pos (div_pos (sub_pos.mpr hp) pi_pos)
    (Real.rpow_pos_of_pos hb (p-2)))).ne'

theorem analytic_eval63 (P : MvPolynomial (Fin n) ℂ) :
    AnalyticOnNhd ℂ (fun y => eval y P) univ := by
  intro x _
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticAt_const
  | add P Q h k => simp only [map_add]; exact h.add k
  | mul_X P i h =>
    simp only [map_mul,eval_X]
    exact h.mul ((ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt x)

theorem mass_pos63 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    0 < ∫ y, polynomialDensity κ P y ∂bergmanLaw n p := by
  letI := bergman_probability hp
  have h : ∃ x : Fin n → ℂ, ‖x‖ < 1 ∧ eval x P ≠ 0 := by
    by_contra! h
    have e : (fun y => eval y P) =ᶠ[𝓝 (0 : Fin n → ℂ)] (fun _ => (0:ℂ)) := by
      filter_upwards [ball_mem_nhds (0 : Fin n → ℂ) zero_lt_one] with x hx
      exact h x (by simpa [mem_ball] using hx)
    have E := (analytic_eval63 P).eq_of_eventuallyEq analyticOnNhd_const e
    apply hP
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    exact congrFun E y
  obtain ⟨x,hx,he⟩ := h
  have c := polynomial_cont hk P
  have hx' : polynomialDensity κ P x ≠ 0 :=
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr he) κ).ne'
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (c.continuousAt.eventually_ne hx')
  apply (integral_pos_iff_support_of_nonneg (polynomial_nonneg κ P) (joint_cont_integrable hp c)).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (show ball x r ⊆ Function.support (polynomialDensity κ P) from hb))
  rw [bergmanLaw,Measure.pi_ball _ _ hr]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (disk_ball_pos63 hp ((norm_le_pi_norm x i).trans_lt hx) hr).ne')

#print axioms mass_pos63
end Helson

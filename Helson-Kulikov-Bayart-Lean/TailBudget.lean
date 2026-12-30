import TailIntegral
noncomputable section
namespace Helson
open Real MeasureTheory MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem centered_bdd (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ M : ℝ, ∀ᵐ z ∂bergman p, recentered p g w z ≤ M := by
  have hc : ContinuousOn (recentered p g w) (Metric.closedBall 0 1) := by
    have hj := jac_continuous hp (show ‖-w‖ < 1 by rwa [norm_neg])
    rw [neg_neg] at hj
    have hf : ContinuousOn (phi w) (Metric.closedBall 0 1) := by
      intro z hz
      rw [Metric.mem_closedBall,dist_zero_right] at hz
      apply ContinuousAt.continuousWithinAt
      unfold phi
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (phi_denom hw hz)
    exact hj.mul (cg.comp_continuousOn hf)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image hc
  refine ⟨M,?_⟩
  filter_upwards [disk_ae p] with z hz
  exact hM ⟨z,by rwa [Metric.mem_closedBall,dist_zero_right],rfl⟩

theorem tail_algebra (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    {D d K T : ℝ} (hK : 0 < K) (hd : 0 ≤ d) (hs : d ≤ 5*K*D)
    (ht : (κ-1)/4*T ≤ D+(p/(p-1)+36+16/(κ-1))*d) :
    T ≤ (4*(1+270*K)/(p-1)^2)*D := by
  have hD := nonneg_of_mul_nonneg_right (hd.trans hs) (by positivity : 0 < 5*K)
  have he := sub_pos.mpr hp
  have hf : 0 < κ-1 := by linarith
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 16) he (sub_le_sub_right hk 1)
  have h1 : (p/(p-1)+36+16/(κ-1))*(p-1) ≤ 54 := by
    apply le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) he.le)
    rw [add_mul,add_mul,div_mul_cancel₀ _ he.ne',div_mul_cancel₀ _ he.ne']
    linarith
  have h2 := mul_le_mul_of_nonneg_right ht he.le
  have h3 := mul_le_mul_of_nonneg_right h1 hd
  have h4 := mul_le_mul_of_nonneg_left (show p-1 ≤ 1 by linarith) hD
  have h5 : (κ-1)*(p-1)*T ≤ 4*(1+270*K)*D := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (p-1)^2)]
  rcases le_total T 0 with ht0|ht0
  · exact (mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _)).trans (by positivity)
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk he.le) ht0]

#print axioms tail_algebra

theorem marginal_tail (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g w
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    tailCost p f ≤ (4*(1+270*stabilityConstant 1632)/(p-1)^2) * diskDeficit p g := by
  intro g f hl
  have hk := hp.trans_le hpk
  have cg := poly_marginal_cont hp hk P j
  have mg := recentered_meas p cg.measurable w
  have hg := recentered_nonneg p (poly_marginal_nonneg p κ P j) hw
  have ng := recentered_mass hp g hw (poly_marginal_mass hp hk P hn j)
  have hs := recentered_sqrt_mean hp hk P j hw
  obtain ⟨A,da,ha,hd⟩ := sharp_support hp hk P j hw 0 (by simp)
  have ht := tail_integral hp hk hu f mg hg ng (centered_bdd hp cg hw) hs hl A da ha hd
  rw [show diskDeficit p f = diskDeficit p g from recentered_deficit hp g hw] at ht
  have hb := marginal_stability_by_levels hp hpk hu P hn j hw
    (order_of_capacity disk_capacity hp hk hu P hn j) hl
  have hd0 : 0 ≤ 1-f 0 := (integral_nonneg (fun z => sq_nonneg (√(f z)-√(f 0)))).trans
    (centered_hellinger hp f mg hg ng hs).2
  exact tail_algebra hp hpk hu (stability_pos (by norm_num : (1:ℝ) ≤ 1632))
    hd0 ((le_add_of_nonneg_right (sq_nonneg _)).trans hb) ht

#print axioms marginal_tail
end Helson

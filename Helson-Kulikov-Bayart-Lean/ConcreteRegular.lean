import TwoEnergies
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped ComplexConjugate

theorem disk_lip_of_smooth {f : ℂ → ℂ} (hd : ∀ z : ℂ, ‖z‖ ≤ 1 → ContDiffAt ℝ 1 f z) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖f z-f w‖ ≤ L*‖z-w‖ := by
  have hc : ContinuousOn (fderiv ℝ f) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact ((hd z hz).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro z w hz hw
  apply (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
  · intro x hx
    exact (hd x (by simpa using hx)).differentiableAt le_rfl
  · exact fun x hx => (hC x hx).trans (le_max_left _ _)
  · simpa using hw
  · simpa using hz

theorem positive_div_square {c : ℝ} (hc : 0 < c) {u : ℂ} (hu : 0 < u.re) :
    (c:ℂ)/u^2 ∈ Complex.slitPlane := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hd := Complex.normSq_pos.mpr (pow_ne_zero 2 hn)
  rw [Complex.mem_slitPlane_iff]
  by_cases h : u.im = 0
  · left
    rw [Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero]
    apply div_pos _ hd
    rw [sq,Complex.mul_re,h]
    simp
    positivity
  · right
    rw [Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,zero_sub]
    apply neg_ne_zero.mpr
    apply div_ne_zero _ hd.ne'
    apply mul_ne_zero hc.ne'
    rw [sq,Complex.mul_im]
    have he : u.re*u.im+u.im*u.re = 2*u.re*u.im := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu.ne') h

def smoothKernel (p κ : ℝ) (w z : ℂ) :=
  mazur κ ((((1-‖w‖^2 : ℝ) : ℂ) / (1+conj (-w)*z)^2) ^ ((p/κ : ℝ) : ℂ))

theorem kernel_smooth (p κ : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℝ 1 (smoothKernel p κ w) z := by
  let c := 1-‖w‖^2
  let D := fun x : ℂ => 1+conj (-w)*x
  let F := fun x : ℂ => ((c:ℂ)/(D x)^2)^((p/κ : ℝ) : ℂ)
  have hc : 0 < c := by unfold c; nlinarith [norm_nonneg w]
  have hu : 0 < (D z).re := by
    have hm : ‖conj (-w)*z‖ < 1 := by
      rw [norm_mul,Complex.norm_conj,norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw
    unfold D
    rw [Complex.add_re,Complex.one_re]
    linarith [neg_le_abs (conj (-w)*z).re, Complex.abs_re_le_norm (conj (-w)*z)]
  have hn : D z ≠ 0 := by intro h; simp [h] at hu
  have ha : AnalyticAt ℂ D z := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hb : AnalyticAt ℂ F z :=
    (analyticAt_const.div (ha.pow 2) (pow_ne_zero 2 hn)).cpow analyticAt_const
      (positive_div_square hc hu)
  have hf : ContDiffAt ℝ 1 F z := hb.contDiffAt.restrict_scalars ℝ
  have h0 : F z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl
    (div_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (pow_ne_zero 2 hn)))
  have ht : ContDiffAt ℝ 1 (fun x => ‖F x‖^(κ/2-1)) z :=
    (hf.norm ℂ h0).rpow_const_of_ne (norm_ne_zero_iff.mpr h0)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z ht).mul hf

theorem concrete_gap {p κ : ℝ} (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1)
    (B : OneDisk p) (hb : ⇑B =ᵐ[bergman p] smoothKernel p κ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, oneGap B θ ≤ 2*C*(1-Real.cos θ) := by
  obtain ⟨L,hL,h⟩ := disk_lip_of_smooth (fun _ hz => kernel_smooth p κ hw hz)
  exact ⟨L^2,sq_nonneg _,gap_of_lipschitz hp B hb hL h⟩

#print axioms concrete_gap
end Helson

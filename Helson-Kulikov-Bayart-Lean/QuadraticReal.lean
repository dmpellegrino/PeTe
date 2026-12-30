import Means

noncomputable section
namespace Helson
open Metric Set Filter
open scoped ComplexConjugate Topology

/-- The second Schwarz estimate, with a little slack in the range of the first slope. -/
theorem double_schwarz (F : ℂ → ℂ) (dF : DifferentiableOn ℂ F (ball 0 (1/2)))
    (h0 : F 0 = 0) (h1 : deriv F 0 = 0) (hb : ∀ z, ‖z‖ < 1/2 → ‖F z‖ < 1)
    (z : ℂ) (hz : ‖z‖ < 1/2) : ‖F z‖ ≤ 6 * ‖z‖^2 := by
  have hm : MapsTo F (ball 0 (1/2)) (ball (F 0) 1) := by
    intro w hw
    rw [mem_ball, h0, dist_zero_right]
    exact hb w (by rwa [mem_ball, dist_zero_right] at hw)
  have dg := (Complex.differentiableOn_dslope
    (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2))).mpr dF
  have hg : dslope F 0 0 = 0 := by rw [dslope_same, h1]
  have hm' : MapsTo (dslope F 0) (ball 0 (1/2)) (ball (dslope F 0 0) 3) := by
    intro w hw
    rw [mem_ball, hg, dist_zero_right]
    exact lt_of_le_of_lt (Complex.norm_dslope_le_div_of_mapsTo_ball dF hm hw) (by norm_num)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball dg hm'
    (show z ∈ ball 0 (1/2) by rwa [mem_ball, dist_zero_right])
  rw [hg, dist_zero_right, dist_zero_right] at h
  have he := sub_smul_dslope F 0 z
  rw [h0, sub_zero, sub_zero] at he
  rw [← he, norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem half_plane_norm {B : ℝ} (hB : 0 < B) {a : ℂ} (ha : a.re ≤ B) :
    ‖a‖ < ‖((3*B : ℝ) : ℂ) - a‖ := by
  have hs : ‖a‖^2 < ‖((3*B : ℝ) : ℂ) - a‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re]
    nlinarith [mul_le_mul_of_nonneg_left ha hB.le]
  nlinarith [norm_nonneg a, norm_nonneg (((3*B : ℝ) : ℂ) - a)]

theorem quadratic_real_of_deriv (H : ℂ → ℂ) (dH : DifferentiableOn ℂ H (closedBall 0 1))
    (h0 : H 0 = 0) {B : ℝ} (hB : 0 < B) (hb : ∀ z, ‖z‖ ≤ 1/2 → (H z).re ≤ B)
    (h1 : deriv H 0 = 0) (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    |(H z).re| ≤ 32*B*‖z‖^2 := by
  let c := ((3*B : ℝ) : ℂ)
  let F := fun w => H w / (c - H w)
  have hd {w : ℂ} (hw : ‖w‖ ≤ 1/2) : c - H w ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (half_plane_norm hB (hb w hw)))
  have dh : DifferentiableOn ℂ H (ball 0 (1/2)) :=
    dH.mono ((ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)).trans ball_subset_closedBall)
  have df : DifferentiableOn ℂ F (ball 0 (1/2)) :=
    dh.div (differentiableOn_const c |>.sub dh)
      (fun w hw => hd (by rw [mem_ball, dist_zero_right] at hw; exact hw.le))
  have hF : deriv F 0 = 0 := by
    have d := (dh.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt
    have hh := (d.div (d.const_sub c) (hd (by norm_num))).deriv
    simpa [F, h0, h1] using hh
  have hmap (w : ℂ) (hw : ‖w‖ < 1/2) : ‖F w‖ < 1 := by
    rw [show F w = H w / (c - H w) from rfl, norm_div,
      div_lt_one (norm_pos_iff.mpr (hd hw.le))]
    exact half_plane_norm hB (hb w hw.le)
  have hx := double_schwarz F df (by simp [F,h0]) hF hmap z (by linarith)
  unfold F at hx
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hd (by linarith)))] at hx
  have hc : ‖c‖ = 3*B := by
    rw [show c = ((3*B : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have ht := hx.trans (mul_le_mul_of_nonneg_left (norm_sub_le c (H z)) (by positivity))
  rw [hc] at ht
  have hu : 6*‖z‖^2 ≤ 3/8 := by nlinarith [norm_nonneg z]
  apply (Complex.abs_re_le_norm _).trans
  linarith only [ht, mul_le_mul_of_nonneg_right hu (norm_nonneg (H z)), norm_nonneg (H z)]

theorem quadratic_deriv_zero (H : ℂ → ℂ) (dH : DifferentiableOn ℂ H (closedBall 0 1))
    (h0 : H 0 = 0) (hm : ∀ z, ‖z‖ ≤ 1/2 → (H z).re ≤ 8*‖z‖^2) :
    deriv H 0 = 0 := by
  let v := conj (deriv H 0)
  have d : HasDerivAt H (deriv H 0) 0 :=
    (dH.differentiableAt (closedBall_mem_nhds 0 zero_lt_one)).hasDerivAt
  have dc : HasDerivAt (fun t : ℂ => H (t*v)) (deriv H 0*v) ((0:ℝ) : ℂ) := by
    have dv : HasDerivAt (fun t : ℂ => t*v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℂ)).mul_const v
    rw [Complex.ofReal_zero]
    exact (show HasDerivAt H (deriv H 0) ((fun t : ℂ => t*v) 0) by simpa using d).comp 0 dv
  let f := fun t : ℝ => (H (t*v)).re - 8*‖v‖^2*t^2
  have df : HasDerivAt f (deriv H 0*v).re 0 := by
    have dt := (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul (8*‖v‖^2))
    simpa [f] using dc.real_of_complex.sub dt
  have hmax : IsLocalMax f 0 := by
    have hc : Continuous (fun t : ℝ => ‖(t:ℂ)*v‖) := by fun_prop
    have hh : ∀ᶠ t : ℝ in 𝓝 0, ‖(t:ℂ)*v‖ < 1/2 :=
      hc.continuousAt.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hh] with t ht
    have hw := hm (t*v) ht.le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at hw
    simp only [f, Complex.ofReal_zero, zero_mul, h0, Complex.zero_re, zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero, sub_zero]
    linarith
  have hq := hmax.hasDerivAt_eq_zero df
  unfold v at hq
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hq
  exact hq

theorem quadratic_real (H : ℂ → ℂ) (dH : DifferentiableOn ℂ H (Metric.closedBall 0 1))
    (h0 : H 0 = 0) {B : ℝ} (hB : 0 < B) (hb : ∀ z, ‖z‖ ≤ 1/2 → (H z).re ≤ B)
    (hm : ∀ z, ‖z‖ ≤ 1/2 → (H z).re ≤ 8*‖z‖^2) (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
    |(H z).re| ≤ 32*B*‖z‖^2 :=
  quadratic_real_of_deriv H dH h0 hB hb (quadratic_deriv_zero H dH h0 hm) z hz

#print axioms double_schwarz
#print axioms half_plane_norm
#print axioms quadratic_real_of_deriv
#print axioms quadratic_deriv_zero
#print axioms quadratic_real
end Helson

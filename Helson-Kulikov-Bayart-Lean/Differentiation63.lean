import Point63
import Bound63
import Major63
import TiltBound63
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Filter Topology
variable {n : ℕ} {p r b : ℝ}

set_option maxHeartbeats 600000 in
theorem mass_deriv63 (hr : 1 ≤ r) (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (mass63 r P) (massSlope63 p (r*p) (path63 r P p) (mass63 r P p)) p := by
  let ε := (p-1)/2
  let b := p-ε
  let c := p+ε
  have hε : 0 < ε := by unfold ε; linarith
  have hb : 1 < b := by unfold b ε; linarith
  have ht (t : ℝ) (h : t ∈ Metric.ball p ε) : t ∈ Set.Icc b c := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    unfold b c
    constructor <;> linarith
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  letI := bergman_law_probability n hb
  let μ := bergmanLaw n b
  let F := fun t (y : Fin n → ℂ) => tilt63 b t y * polynomialDensity (r*t) (path63 r P t) y
  let G := fun t (y : Fin n → ℂ) => tilt63 b t y * integrand63 t (r*t) (path63 r P t) y
  let K := ((c-1)/(b-1))^n
  obtain ⟨M,hM,h⟩ := path_bound63 hr P (c := c) hb
  let L := fun y : Fin n → ℂ => log (∏ j, diskV b (y j))
  let B := fun y => K * major63 n b c M (L y)
  have hi : Integrable L μ := product_log_integrable n hb (disk_log_integrable hb)
  have ib : Integrable B μ :=
    ((((integrable_const M).add ((hi.norm.const_mul c).const_mul M)).add
      (integrable_const (M*(n*(c/(b-1)))))).add (integrable_const (M/2))).const_mul K
  have mf (t) : Measurable (F t) := by
    unfold F polynomialDensity
    apply (tilt_meas63 n b t).mul
    have e := (path63 r P t).continuous_eval.measurable
    fun_prop
  have im : Integrable (F p) μ := by
    apply (integrable_const (K*M)).mono' (mf p).aestronglyMeasurable
    filter_upwards [interior_ae n hb] with y hy
    have t := ht p (Metric.mem_ball_self hε)
    unfold F
    rw [norm_mul,norm_of_nonneg (polynomial_nonneg _ _ _)]
    exact mul_le_mul (tilt_bound63 hb t.1 t.2 y hy)
      (h p t y ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (hy j).le)).1
      (polynomial_nonneg _ _ _) ((norm_nonneg _).trans (tilt_bound63 hb t.1 t.2 y hy))
  have mg : Measurable (G p) := (tilt_meas63 n b p).mul (meas63 _ _ _)
  have bd : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball p ε, ‖G t y‖ ≤ B y := by
    filter_upwards [interior_ae n hb] with y hy
    intro t ht'
    have s := ht t ht'
    have j := tilt_bound63 hb s.1 s.2 y hy
    unfold G
    rw [norm_mul]
    exact mul_le_mul j (major_bound63 hb hb s.1 s.2 _ y hy
      (h t s y ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hy i).le)))
      (norm_nonneg _) ((norm_nonneg _).trans j)
  have diff : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball p ε, HasDerivAt (F · y) (G t y) t := by
    filter_upwards [interior_ae n hb] with y hy
    exact fun t st => point63 hb hr (hb.trans_le (ht t st).1) P y hy
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hε
    (Eventually.of_forall fun t => (mf t).aestronglyMeasurable) im mg.aestronglyMeasurable bd ib diff).2
  have eg : (∫ y, G p y ∂μ) = massSlope63 p (r*p) (path63 r P p) (mass63 r P p) :=
    (tilt_integral63 hb hp (integrand63 p (r*p) (path63 r P p))).symm.trans
      (integrand_int63 hp hk _).2
  rw [eg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with t ht'
  exact tilt_integral63 hb ht' _

#print axioms mass_deriv63
end Helson

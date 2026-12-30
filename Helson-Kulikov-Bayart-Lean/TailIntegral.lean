import LogSupport
import TailScalar
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {p κ : ℝ}

theorem tail_integral (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (g : ℂ → ℝ) (mg : Measurable g) (hg : ∀ z, 0 ≤ g z)
    (ng : ∫ z, g z ∂bergman p = 1) (bg : ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M)
    (hs : √(g 0) ≤ ∫ z, √(g z) ∂bergman p)
    (hl : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0)
    (A : ℂ → ℂ) (da : DifferentiableOn ℂ A (Metric.closedBall 0 1))
    (ha : (A 0).re = g 0) (hd : ∀ z, ‖z‖ ≤ 1 → (A z).re ≤ g z ∧
      (A z).re ≤ κ*((g 0)^(1-1/κ)*(g z)^(1/κ))+(1-κ)*g 0) :
    (κ-1)/4 * tailCost p g ≤ diskDeficit p g +
      (p/(p-1) + 36 + 16/(κ-1))*(1-g 0) := by
  letI := bergman_probability hp
  let μ := bergman p
  let E := {z | 4 < g z}
  have me : MeasurableSet E := measurableSet_lt measurable_const mg
  have ig := (sqrt_density hp g mg hg ng).1
  have ie := ent_integrable mg hg bg (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ hz => diskV_pos p hz)
  obtain ⟨ia,ea⟩ := log_support_mean hp A da
  obtain ⟨ih,eh⟩ := centered_hellinger hp g mg hg ng hs
  have hm : g 0 ≤ 1 := by
    linarith [integral_nonneg (μ := bergman p) (fun z => sq_nonneg (√(g z)-√(g 0)))]
  have ht := centered_tail hp g mg hg ng hs (le_refl 4)
  have i1 := ie.neg.add ia
  have i2 := ig.sub (integrable_const (1:ℝ))
  have i3 := (ih.add (integrable_const (1-g 0))).const_mul 18
  have i4 := (ig.indicator me).const_mul (4/(κ-1))
  let T := fun z => g z * max 0 (-log (g z * diskV p z))
  have ht0 : 0 ≤ᵐ[bergman p] (fun z => (κ-1)/4 * E.indicator T z) :=
    Filter.Eventually.of_forall fun z => mul_nonneg (by linarith)
      (indicator_nonneg (fun u _ => mul_nonneg (hg u) (le_max_left _ _)) _)
  have h := integral_mono_of_nonneg ht0 (((i1.add i2).add i3).add i4) (by
    filter_upwards [disk_interior hp] with z hz
    have hv : diskV p z ≤ 1 := rpow_le_one (by nlinarith [norm_nonneg z])
      (by nlinarith [sq_nonneg ‖z‖]) (by linarith)
    have hgz : g z * diskV p z ≤ 1 := (mul_comm _ _).le.trans ((hl z hz.le).trans hm)
    simpa only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,T,E,indicator,mem_setOf_eq] using
      cost_point hk hu (hg z) (hg 0) hm (diskV_pos p hz) hv hgz (hd z hz.le).1 (hd z hz.le).2)
  rw [integral_const_mul,integral_indicator me,integral_add' _ i4,integral_add' _ i3,
    integral_add' i1 i2] at h
  · simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply] at h
    rw [integral_add _ ia,integral_neg,ea,ha,integral_sub ig (integrable_const _),
      ng,integral_const,integral_const_mul,integral_add ih (integrable_const _),
      integral_const,integral_const_mul,integral_indicator me] at h
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
    change (κ-1)/4 * tailCost p g ≤ _ at h
    have hc := mul_le_mul_of_nonneg_left ht (by have := sub_pos.mpr hk; positivity : 0 ≤ 4/(κ-1))
    change (4/(κ-1)) * (∫ z in E, g z ∂bergman p) ≤ _ at hc
    change _ ≤ -(∫ z, ent (g z) (diskV p z) ∂bergman p) - p/(p-1) + _
    rw [show 16/(κ-1) = 4*(4/(κ-1)) by ring]
    linarith only [h,hc,eh]
    exact ie.neg
  · exact i1.add i2
  · exact (i1.add i2).add i3

#print axioms tail_integral
end Helson

import IsoperimetricRotation

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

def planeDiv (X Y : ℂ → ℝ) (z : ℂ) :=
  fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I

theorem div_integrable {X Y : ℂ → ℝ} (hx : ContDiff ℝ 1 X) (hy : ContDiff ℝ 1 Y) :
    Integrable (planeDiv X Y) diskArea := by
  have c : Continuous (planeDiv X Y) :=
    ((hx.continuous_fderiv le_rfl).clm_apply continuous_const).add
      ((hy.continuous_fderiv le_rfl).clm_apply continuous_const)
  exact c.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem flux_scalar {x y a b w : ℝ} (h : a^2+b^2 ≤ w) :
    -(x*a+y*b) ≤ Real.sqrt (x^2+y^2) * Real.sqrt w := by
  rw [← Real.sqrt_mul (by positivity)]
  apply le_trans (le_abs_self _)
  rw [abs_neg, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith only [sq_nonneg (x*b-y*a), mul_le_mul_of_nonneg_left h
    (show 0 ≤ x^2+y^2 by positivity)]

theorem product_flux {g X : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (cx : ContDiff ℝ 1 X) (d : ℂ) :
    Integrable (fun z => fderiv ℝ (fun w => g w * X w) z d) diskArea ∧
    (∫ z, fderiv ℝ (fun w => g w * X w) z d ∂diskArea) = 0 := by
  apply disk_flux (cg.mul cx) _ d
  apply Subset.trans _ hs
  apply closure_mono
  intro z hz
  change g z * X z ≠ 0 at hz
  exact left_ne_zero_of_mul hz

theorem flux_comparison {g X Y : ℂ → ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) (cx : ContDiff ℝ 1 X) (cy : ContDiff ℝ 1 Y)
    (hw : ∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) :
    (∫ z, g z * planeDiv X Y z ∂diskArea) ≤
      ∫ z, Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) ∂diskArea := by
  obtain ⟨ix,ex⟩ := product_flux cg hs cx 1
  obtain ⟨iy,ey⟩ := product_flux cg hs cy Complex.I
  have cd : Continuous (planeDiv X Y) :=
    ((cx.continuous_fderiv le_rfl).clm_apply continuous_const).add
      ((cy.continuous_fderiv le_rfl).clm_apply continuous_const)
  have ig : Integrable (fun z => g z * planeDiv X Y z) diskArea :=
    (cg.continuous.mul cd).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h := integral_mono_ae ig ((ix.add'' iy).add'' (variation_integrable cg hs))
  rw [integral_add (ix.add'' iy) (variation_integrable cg hs), integral_add ix iy,
    ex, ey, zero_add, zero_add] at h
  apply h
  filter_upwards [in_disk_area] with z hz
  have dg := (cg.differentiable le_rfl z).hasFDerivAt
  have dx := (cx.differentiable le_rfl z).hasFDerivAt
  have dy := (cy.differentiable le_rfl z).hasFDerivAt
  rw [(dg.mul dx).fderiv, (dg.mul dy).fderiv]
  simp only [planeDiv, planeEnergy, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  linarith only [flux_scalar (x := fderiv ℝ g z 1) (y := fderiv ℝ g z Complex.I) (hw z hz)]

#print axioms div_integrable
#print axioms flux_scalar
#print axioms product_flux
#print axioms flux_comparison
end Helson

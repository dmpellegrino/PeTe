import EscapeMax
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real
variable {n : ℕ} {p κ : ℝ}

def polyLaw (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  (bergmanLaw n p).withDensity (fun y => ENNReal.ofReal (polynomialDensity κ P y))

theorem poly_probability (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    IsProbabilityMeasure (polyLaw p κ P) := by
  have hi := joint_cont_integrable hp (polynomial_cont hk P)
  have h : 0 ≤ᵐ[bergmanLaw n p] polynomialDensity κ P :=
    Filter.Eventually.of_forall (polynomial_nonneg κ P)
  constructor
  rw [polyLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi h,hn,ENNReal.ofReal_one]

theorem radial_integrable_law (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    Integrable (fun y => radialDepth (y j)) (polyLaw p κ P) := by
  letI := bergman_law_probability n hp
  have h := disk_log_integrable hp
  have hi : Integrable (fun y => log (diskV p (y j))) (bergmanLaw n p) :=
    ((bergman_coordinate hp j).integrable_comp h.aestronglyMeasurable).mpr h
  have hi' : Integrable (fun y => radialDepth (y j)) (bergmanLaw n p) := by
    apply ((integrable_const (0:ℝ)).sup (hi.div_const p).neg).congr
    filter_upwards [interior_ae n hp] with y hy
    have hz : 0 < 1-‖y j‖^2 := by nlinarith [hy j,norm_nonneg (y j)]
    change max 0 (-(log (diskV p (y j))/p)) = _
    rw [diskV,log_rpow hz,mul_div_cancel_left₀ _ (by linarith : p ≠ 0)]
    rfl
  obtain ⟨C,hC⟩ := joint_bdd hp (polynomial_cont hk P).norm
  rw [polyLaw,integrable_withDensity_iff_integrable_smul'
    (polynomial_cont hk P).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (polynomial_nonneg κ P _)]
  exact hi'.bdd_mul' (polynomial_cont hk P).aestronglyMeasurable hC

#print axioms poly_probability
#print axioms radial_integrable_law
end Helson

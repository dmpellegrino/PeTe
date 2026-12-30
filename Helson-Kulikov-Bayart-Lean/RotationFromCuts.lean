import Separation
import MarginalStability
import CenteredCut

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {p κ C : ℝ} {n : ℕ}

/-- The centered stability estimate for a polynomial marginal, with the
deficit of the original marginal and no joint or radial hypotheses. -/
theorem marginal_stability_from_cuts (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hc : 1 ≤ C) (j : Fin n) {u : ℂ} (hu' : ‖u‖ < 1) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g u
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    DiskCuts p f → LocalExpansion C f →
    1 - f 0 ≤ stabilityConstant C * diskDeficit p f ∧
    1 - f 0 + (∫ z, |f z - 1| ∂bergman p)^2 ≤
      5 * stabilityConstant C * diskDeficit p g := by
  intro g f hmax cuts he
  have hk := hp.trans_le hpk
  have mg := (poly_marginal_cont hp hk P j).measurable
  have ng := poly_marginal_mass hp hk P hn j
  have hb : f 0 ≤ 1 := by
    unfold f
    rw [recentered_zero]
    exact (marginal_center_bounds hp hk P hn j hu').1
  have hd := centered_from_cuts hp (hpk.trans hu) hc f (recentered_meas p mg u)
    (recentered_mass hp _ hu' ng) hb hmax cuts he (marginal_support hp hpk hu P hn j hu' hc)
  refine ⟨hd, ?_⟩
  have hL := centered_L1 hp f (recentered_meas p mg u)
    (recentered_nonneg p (poly_marginal_nonneg p κ P j) hu')
    (recentered_mass hp _ hu' ng) (recentered_sqrt_mean hp hk P j hu')
  rw [← recentered_deficit hp g hu']
  change _ ≤ 5 * stabilityConstant C * diskDeficit p f
  linarith only [hL, hd]

/-- The analytic inputs here concern the joint deficit, the radial Poisson
estimate, the disk cut inequality and local estimates on the first variation.
The square-root submean and the stability conclusion are derived. -/
theorem rotation_from_cuts (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hd : 0 ≤ jointDeficit p (polynomialDensity κ P))
    (hrad : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s)
    (hc : 1 ≤ C)
    (hlocal : ∀ j (u : ℂ), ‖u‖ < 1 →
      let f := recentered p (polynomialMarginal p κ P j) u
      (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
      DiskCuts p f ∧ LocalExpansion C f) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant C
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, radialPair p κ P s/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  have hk := hp.trans_le hpk
  refine polynomial_rotation_bounds hp hk hu P hn hd hrad (stability_pos hc).le ?_
  intro j u hu' f hmax
  obtain ⟨cuts,he⟩ := hlocal j u hu' hmax
  exact ⟨recentered_sqrt_mean hp hk P j hu',
    (marginal_stability_from_cuts hp hpk hu P hn hc j hu' hmax cuts he).1⟩

#print axioms marginal_stability_from_cuts
#print axioms rotation_from_cuts
end Helson

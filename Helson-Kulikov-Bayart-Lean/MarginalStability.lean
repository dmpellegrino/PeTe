import CenteredMean
import RadialCorrelation

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {p κ : ℝ} {n : ℕ} {w : ℂ}

theorem marginal_center_bounds (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) (hw : ‖w‖ < 1) :
    let g := polynomialMarginal p κ P j
    let M := diskV p w * g w
    M ≤ 1 ∧ (errorL1 p g w)^2 ≤ 4*(1-M) ∧
      (∀ S : ℝ, 4 ≤ S → (∫ z in escapeSet p g w S, g z ∂bergman p) ≤ 4*(1-M)) := by
  let g := polynomialMarginal p κ P j
  have mg := (poly_marginal_cont hp hk P j).measurable
  have hg := poly_marginal_nonneg p κ P j
  have ng := poly_marginal_mass hp hk P hn j
  have hs := recentered_sqrt_mean hp hk P j hw
  have h : (errorL1 p g w)^2 ≤ 4*(1-recentered p g w 0) :=
    centered_L1 hp _ (recentered_meas p mg w) (recentered_nonneg p hg hw)
      (recentered_mass hp g hw ng) hs
  have he (S : ℝ) (hS : 4 ≤ S) := escape_bound hp g mg hg ng hw hs hS
  rw [recentered_zero] at h
  refine ⟨?_, h, fun S hS => ?_⟩
  · change (1-‖w‖^2)^p * g w ≤ 1
    linarith [sq_nonneg (errorL1 p g w)]
  · simpa only [recentered_zero, diskV] using he S hS

#print axioms marginal_center_bounds
end Helson

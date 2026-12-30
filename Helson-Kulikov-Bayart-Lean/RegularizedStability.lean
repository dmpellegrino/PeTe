import LevelApproximation
import SmoothMarginal
import StabilityByLevels

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {p κ : ℝ} {n : ℕ}

/-- The geometric input on regularized, normalized averages only. -/
def RegularizedOrder (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) : Prop :=
  ∀ ρ ∈ Set.Ioc (0:ℝ) 1,
    let f := smoothMarginal p κ ρ P j
    ClosedLevelMonotone p (fun z => diskV p z * (f z / (∫ x, f x ∂bergman p)))

theorem regularized_to_levels (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) (ho : RegularizedOrder p κ P j) :
    LevelMonotone p (fun z => diskV p z * polynomialMarginal p κ P j z) := by
  apply order_by_approximation hp (poly_marginal_cont hp hk P j)
    (poly_marginal_mass hp hk P hn j)
  intro a ha ha'
  have hρ : a^2 ∈ Set.Ioc (0:ℝ) 1 := ⟨pow_pos ha 2, pow_le_one₀ ha.le ha'⟩
  exact ⟨smoothMarginal p κ (a^2) P j, smooth_cont hp hk hρ.1 P j,
    smooth_sandwich hp hk hu ha ha' P j, ho _ hρ⟩

theorem regularized_cuts (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) (ho : RegularizedOrder p κ P j) :
    DiskCuts p (polynomialMarginal p κ P j) ∧ 0 ≤ diskDeficit p (polynomialMarginal p κ P j) := by
  have hc := marginal_cuts_of_levels hp hk P hn j (regularized_to_levels hp hk hu P hn j ho)
  exact ⟨hc, disk_nonneg_of_cuts hp (fun _ hz => (marginal_center_bounds hp hk P hn j hz).1) hc⟩

theorem regularized_stability (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {u : ℂ} (hu' : ‖u‖ < 1)
    (ho : RegularizedOrder p κ P j) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g u
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    1 - f 0 + (∫ z, |f z - 1| ∂bergman p)^2 ≤
      5 * stabilityConstant 1632 * diskDeficit p g := by
  exact marginal_stability_by_levels hp hpk hu P hn j hu'
    (regularized_to_levels hp (hp.trans_le hpk) hu P hn j ho)

theorem regularized_rotation (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hd : 0 ≤ jointDeficit p (polynomialDensity κ P))
    (hrad : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s)
    (ho : ∀ j, RegularizedOrder p κ P j) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, radialPair p κ P s/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  exact rotation_by_levels hp hpk hu P hn hd hrad
    (fun j => regularized_to_levels hp (hp.trans_le hpk) hu P hn j (ho j))

#print axioms regularized_to_levels
#print axioms regularized_cuts
#print axioms regularized_stability
#print axioms regularized_rotation
end Helson

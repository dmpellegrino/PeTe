import DiskComparison
import UniformExpansion

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {p κ : ℝ} {n : ℕ}

theorem marginal_cuts_of_levels (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (j : Fin n)
    (ho : LevelMonotone p (fun z => diskV p z * polynomialMarginal p κ P j z)) :
    DiskCuts p (polynomialMarginal p κ P j) :=
  disk_cuts_of_order hp (poly_marginal_cont hp hk P j).measurable
    (poly_marginal_nonneg p κ P j) (disk_bdd hp (poly_marginal_cont hp hk P j))
    (poly_marginal_mass hp hk P hn j)
    (fun _ hz => (marginal_center_bounds hp hk P hn j hz).1) ho

/-- Only distribution monotonicity for the original marginal is used. -/
theorem marginal_stability_by_levels (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {u : ℂ} (hu' : ‖u‖ < 1)
    (ho : LevelMonotone p (fun z => diskV p z * polynomialMarginal p κ P j z)) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g u
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    1 - f 0 + (∫ z, |f z - 1| ∂bergman p)^2 ≤
      5 * stabilityConstant 1632 * diskDeficit p g := by
  intro g f hmax
  have hk := hp.trans_le hpk
  have hc := original_cut hp (poly_marginal_cont hp hk P j) hu'
    (marginal_cuts_of_levels hp hk P hn j ho)
  exact (marginal_stability_from_cuts hp hpk hu P hn (by norm_num : (1:ℝ) ≤ 1632)
    j hu' hmax hc (marginal_expansion hp hpk hu P hn j hu' hmax)).2

theorem rotation_by_levels (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hd : 0 ≤ jointDeficit p (polynomialDensity κ P))
    (hrad : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s)
    (ho : ∀ j, LevelMonotone p (fun z => diskV p z * polynomialMarginal p κ P j z)) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, radialPair p κ P s/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  refine rotation_from_cuts hp hpk hu P hn hd hrad (by norm_num : (1:ℝ) ≤ 1632) ?_
  intro j u hu' f hmax
  have hk := hp.trans_le hpk
  exact ⟨original_cut hp (poly_marginal_cont hp hk P j) hu'
    (marginal_cuts_of_levels hp hk P hn j (ho j)), marginal_expansion hp hpk hu P hn j hu' hmax⟩

#print axioms marginal_cuts_of_levels
#print axioms marginal_stability_by_levels
#print axioms rotation_by_levels
end Helson

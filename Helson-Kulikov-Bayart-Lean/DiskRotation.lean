import DiskLevels

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ : ℝ}

theorem disk_log_levels (hp : 1 < p)
    {f : ℂ → ℝ} (cf : ContDiff ℝ 2 f) (hf : ∀ w, 0 < f w)
    (hl : ∀ w, 0 ≤ planeLap (fun z => Real.log (f z)) w) :
    ClosedLevelMonotone p (fun z => diskV p z * f z) :=
  levels_of_profile hp cf.continuous (profile_of_capacity disk_capacity
    hp cf.continuous (potential_from_laplacian hp cf hf hl))

theorem disk_joint
    (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    0 ≤ jointDeficit p (polynomialDensity κ P) := by
  have h := marginals_of_capacity (n := n) disk_capacity hp hk
  exact joint_nonneg hp hk hu (geometry_of_profile hp hk hu h) P hn

theorem disk_rotation (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  exact rotation_of_profile hp hpk hu P hn
    (marginals_of_capacity (disk_capacity) hp (hp.trans_le hpk))

#print axioms disk_log_levels
#print axioms disk_joint
#print axioms disk_rotation
end Helson

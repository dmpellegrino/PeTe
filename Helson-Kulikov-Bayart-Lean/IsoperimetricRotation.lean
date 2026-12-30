import DiskIsoperimetry
import SobolevRotation

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ : ℝ}

theorem capacity_of_isoperimetry (geom : DiskIsoperimetry) : DiskCapacity :=
  capacity_of_sobolev (sobolev_of_level_perimeter (level_perimeter_of_isoperimetry geom))

/-- The level theorem for positive C² log-subharmonic functions, conditional only
on isoperimetry in one disk. No normalization or polynomial representation is used. -/
theorem levels_of_isoperimetry (geom : DiskIsoperimetry) (hp : 1 < p)
    {f : ℂ → ℝ} (cf : ContDiff ℝ 2 f) (hf : ∀ w, 0 < f w)
    (hl : ∀ w, 0 ≤ planeLap (fun z => Real.log (f z)) w) :
    ClosedLevelMonotone p (fun z => diskV p z * f z) :=
  levels_of_profile hp cf.continuous (profile_of_capacity (capacity_of_isoperimetry geom)
    hp cf.continuous (potential_from_laplacian hp cf hf hl))

theorem joint_of_isoperimetry (geom : DiskIsoperimetry)
    (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    0 ≤ jointDeficit p (polynomialDensity κ P) := by
  have h := marginals_of_capacity (n := n) (capacity_of_isoperimetry geom) hp hk
  exact joint_nonneg hp hk hu (geometry_of_profile hp hk hu h) P hn

theorem rotation_of_isoperimetry (geom : DiskIsoperimetry) (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
  exact rotation_of_sobolev
    (sobolev_of_level_perimeter (level_perimeter_of_isoperimetry geom)) hp hpk hu P hn

#print axioms capacity_of_isoperimetry
#print axioms levels_of_isoperimetry
#print axioms joint_of_isoperimetry
#print axioms rotation_of_isoperimetry
end Helson

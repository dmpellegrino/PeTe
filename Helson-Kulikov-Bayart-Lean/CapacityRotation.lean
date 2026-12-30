import CapacityProfile
import SmoothPotential
import ProfileRotation

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ ρ : ℝ}

theorem smooth_profile_of_capacity (geom : DiskCapacity) (hp : 1 < p) (hk : 1 < κ)
    (hr : 0 < ρ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    LevelProfile p (fun z => diskV p z * smoothMarginal p κ ρ P j z) :=
  profile_of_capacity geom hp (smooth_cont hp hk hr P j) (smooth_potential hp hk hr P j)

theorem marginals_of_capacity (geom : DiskCapacity) (hp : 1 < p) (hk : 1 < κ) :
    MarginalProfile p κ n := by
  intro m _ P _ j ρ hρ
  exact smooth_profile_of_capacity geom hp hk hρ.1 P j

theorem order_of_capacity (geom : DiskCapacity) (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (j : Fin n) :
    LevelMonotone p (fun z => diskV p z * polynomialMarginal p κ P j z) :=
  regularized_to_levels hp hk hu P hn j
    (geometry_of_profile hp hk hu (marginals_of_capacity geom hp hk (n := n)) n le_rfl P hn j)

#print axioms smooth_profile_of_capacity
#print axioms marginals_of_capacity
#print axioms order_of_capacity
end Helson

import Orthogonal64
import Moment64
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real
variable {n : ℕ} {r a : ℝ}

def weightedSum64 (w : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  ∑ j ∈ P.support, W w sampleConstant63 (fun i => j i) *
    (‖coeff j P‖^2 / d w (fun i => j i))

theorem final_mass64 (hr : 1 ≤ r) (ha : 1 < a) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) : mass63 r P a = weightedSum64 (a-1) P := by
  unfold mass63 polynomialDensity weightedSum64
  simp only [he,rpow_two]
  rw [orthogonal64 ha,path63_support]
  apply Finset.sum_congr rfl
  intro j _
  rw [endpoint_coeff63 hr he]
  simp_rw [moment64 ha]
  rw [Finset.prod_inv_distrib,d,div_eq_mul_inv,mul_assoc]

#print axioms final_mass64
end Helson

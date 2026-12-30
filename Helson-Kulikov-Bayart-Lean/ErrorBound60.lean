import PolynomialControl
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ R : ℝ} {w : Fin n → ℂ}

theorem error_mass_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hw : ∀ j, ‖w j‖ < 1) (hc : centeredAt p (polynomialMarginal p κ P) w)
    (hr : 1 ≤ R) (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    errorMass p R (polynomialMarginal p κ P) w ≤
      (4*(1+270*stabilityConstant 1632)/(p-1)^2)*marginalLoss p (polynomialMarginal p κ P)+32 := by
  have cg := poly_marginal_cont hp (hp.trans_le hpk) P
  refine (error_split hp hr hw cg (poly_marginal_nonneg p κ P) he).trans (add_le_add ?_ le_rfl)
  rw [marginalLoss,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [inner_change hp (cg j).measurable (hw j)]
  exact marginal_tail hp hpk hu P hn j (hw j) (hc j)

#print axioms error_mass_bound
end Helson

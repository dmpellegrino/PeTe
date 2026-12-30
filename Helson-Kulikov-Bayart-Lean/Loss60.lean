import PolynomialControl
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

theorem loss60 {n : ℕ} {p κ : ℝ} (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    0 ≤ marginalLoss p (polynomialMarginal p κ P) := by
  obtain ⟨w,_,_,_,_,_,hf,_⟩ := integrated_weight hp hk hu P hn
  have hs := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  refine nonneg_of_mul_nonneg_right (le_trans ?_ hf) (by positivity)
  exact Finset.sum_nonneg fun j _ => integral_nonneg (poly_marginal_nonneg p κ P j)

#print axioms loss60
end Helson

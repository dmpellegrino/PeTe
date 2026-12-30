import SliceMass61
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
variable {n m : ℕ} {p κ : ℝ}

theorem section_orbit61 (hp : 1 < p) (hk : 1 < κ)
    {P : MvPolynomial (Fin n) ℂ} (hm : P.IsHomogeneous m)
    (S : Finset (Fin n)) (y : Fin n → ℂ) :
    (∫ x, orbitMean (polynomialDensity κ (maskPoly61 S x P)) y ∂bergmanLaw n p) =
      marg61 p (polynomialDensity κ P) Sᶜ y := by
  let Q := maskPoly61 Sᶜ y P
  have e (x : Fin n → ℂ) : orbitMean (polynomialDensity κ (maskPoly61 S x P)) y =
      orbitMean (polynomialDensity κ Q) x := by
    unfold orbitMean
    simp_rw [mask_density_compl61 hm κ S x y]
    have h : -π ≤ π := by linarith [pi_pos]
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_neg (a := -π) (b := π)
        (fun t => polynomialDensity κ Q (orbit t x)),neg_neg]
  simp_rw [e]
  exact (orbit_mass hp (polynomial_cont hk Q) (polynomial_nonneg κ Q)).trans
    (sliceMass61 p κ P Sᶜ y)

#print axioms section_orbit61
end Helson

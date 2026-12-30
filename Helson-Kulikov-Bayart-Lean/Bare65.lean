import Parseval64
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ}
def bareMass65 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) (t : ℝ) :=
  ∫ y, polynomialDensity (r*t) P y ∂bergmanLaw n t
def bareSlope65 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (Z : ℝ) :=
  (rawEnt63 p κ P + Z*(n*(p/(p-1))))/p
end Helson

import SobolevTails

noncomputable section
namespace Helson
open MeasureTheory

def dualTail (g : ℂ → ℝ) (c t : ℝ) :=
  ∫ z, (if t ≤ g z then (g z + c)*tauWeight z else 0) ∂diskArea

end Helson

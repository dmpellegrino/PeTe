import SobolevTails
import EnergyCauchy

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

/-- Sharp first-order Sobolev inequality on the hyperbolic disk, with the
area and gradient normalizations used in DiskCapacity. -/
def DiskSobolev : Prop :=
  ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ Metric.ball (0:ℂ) 1 → (∀ z, 0 ≤ g z) →
    4*π * ((∫ z, g z ^ 2 * tauWeight z ∂diskArea) + (∫ z, g z * tauWeight z ∂diskArea)^2) ≤
      (∫ z, Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) ∂diskArea)^2

theorem capacity_of_sobolev (geom : DiskSobolev) : DiskCapacity := by
  intro g cg hs hg r hr hb
  obtain ⟨i0,ir⟩ := compact_tails cg.continuous hs hr
  rw [mul_assoc (4*π)]
  exact (mul_le_mul_of_nonneg_left (sobolev_tails cg hs hg hr) (by positivity : 0 ≤ 4*π)).trans
    ((geom g cg hs hg).trans (energy_cauchy cg hg hr hb i0 ir))

#print axioms capacity_of_sobolev
end Helson

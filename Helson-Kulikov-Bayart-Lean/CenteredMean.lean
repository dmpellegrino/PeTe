import DiskSubmean
import PolynomialWitness
import PolySlice
import SliceWeight
import SquareSlice
import SqrtAverage

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

variable {n : ℕ} {p κ : ℝ} {w : ℂ}

theorem slice_submean (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (hw : ‖w‖ < 1) (y : Fin n → ℂ) :
    sliceWeight p κ P j w 0 y ≤ ∫ z, sliceWeight p κ P j w z y ∂bergman p := by
  let i := fun z : ℂ => (z,y)
  have ci : Continuous i := by unfold i; fun_prop
  have hi : Set.MapsTo i (Metric.closedBall 0 1)
      ((Metric.closedBall 0 1) ×ˢ (Set.univ : Set (Fin n → ℂ))) := fun _ hz => ⟨hz, trivial⟩
  have mv := (sliceWeight_meas p κ P j w).comp ci.measurable
  have cv := (sliceWeight_cont hp hk P j hw).comp ci.continuousOn hi
  apply disk_submean hp (fun z => sliceWeight p κ P j w z y) mv cv
  intro z hz
  obtain ⟨Q,hQ⟩ := exists_slice P j y
  have h := witness_mul (witness_jac hw hz (p/2)) (witness_poly hw hz Q
    (show (0:ℝ) < κ/2 by linarith)) (by positivity)
  simpa only [BoundaryWitness, sliceWeight, hQ, zero_mul] using h

theorem recentered_sqrt_mean (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (hw : ‖w‖ < 1) :
    Real.sqrt (recentered p (polynomialMarginal p κ P j) w 0) ≤
      ∫ z, Real.sqrt (recentered p (polynomialMarginal p κ P j) w z) ∂bergman p := by
  have h := sqrt_average hp (sliceWeight p κ P j w) (sliceWeight_meas p κ P j w)
    ((sliceWeight_cont hp hk P j hw).mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
    (sliceWeight_nonneg p κ P j hw) (slice_submean hp hk P j hw)
  simp only [sliceWeight, square_slice p κ P j hw] at h
  exact h

#print axioms slice_submean
#print axioms recentered_sqrt_mean
end Helson

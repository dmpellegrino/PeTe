import DiskMap
noncomputable section
namespace Helson
open MeasureTheory Metric
open scoped ComplexConjugate

theorem complex_det (u : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).det = ‖u‖^2 := by
  rw [Complex.sq_norm, ← Algebra.norm_complex_apply, Algebra.norm_apply]
  change LinearMap.det ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) u).restrictScalars ℝ).toLinearMap = _
  congr 1
  apply LinearMap.ext
  intro z
  exact mul_comm z u

theorem phi_area {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : ℂ}
    (hw : ‖w‖ < 1) (F : ℂ → E) :
    (∫ z, F z ∂diskArea) = ∫ z, (jac w z ^ 2 : ℝ) • F (phi w z) ∂diskArea := by
  let D := closedBall (0 : ℂ) 1
  have mem (z : ℂ) : z ∈ D ↔ ‖z‖ ≤ 1 := by simp [D]
  have hinj : Set.InjOn (phi w) D := by
    intro z hz y hy e
    rw [← phi_left hw ((mem z).mp hz), e, phi_left hw ((mem y).mp hy)]
  have him : phi w '' D = D := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem _).mpr (phi_disk hw ((mem y).mp hy))
    · intro hz
      have hn : ‖-w‖ < 1 := by rwa [norm_neg]
      refine ⟨phi (-w) z, (mem _).mpr (phi_disk hn ((mem z).mp hz)), ?_⟩
      simpa only [neg_neg] using phi_left hn ((mem z).mp hz)
  let A := fun z : ℂ => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((1-conj w*w)/(1+conj w*z)^2)).restrictScalars ℝ
  have hd : ∀ z ∈ D, HasFDerivWithinAt (phi w) (A z) D z :=
    fun z hz => ((phi_deriv hw ((mem z).mp hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ)
    isClosed_closedBall.measurableSet hd hinj F
  rw [him] at h
  refine h.trans ?_
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro z hz
  dsimp only [A]
  rw [complex_det, phi_deriv_norm hw ((mem z).mp hz), abs_of_nonneg (sq_nonneg _)]

#print axioms complex_det
#print axioms phi_area
end Helson

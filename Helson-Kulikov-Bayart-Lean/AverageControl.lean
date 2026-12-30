import KernelRatio
import BergmanAverage
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {p κ X θ : ℝ}

def rotationConstant : ℝ := 3584000000000000 * (8*π) + 4096

theorem average_control (hp : 1 < p) (hu : p ≤ 2) {Z : ℂ → ℂ}
    (cu : ContinuousOn (fun z => ‖Z z‖^2) (Metric.closedBall 0 1))
    {T : Set ℂ} (mt : MeasurableSet T) (hd : ∀ z ∈ T, radialDepth z ≤ X)
    (h : ∀ z ∈ T, ‖z‖ < 1 →
      let r := exp (-X)/8
      ‖Z z - Z (turn θ z)‖^2 ≤ 3584000000000000*fracGap κ (exp X) θ *
        (1/r^2 * ∫ u in Metric.ball z (2*r), ‖Z u‖^2)) :
    (∫ z in T, ‖Z z - Z (turn θ z)‖^2 ∂bergman p) ≤
      rotationConstant * fracGap κ (exp X) θ * ∫ z, ‖Z z‖^2 ∂bergman p := by
  let r := exp (-X)/8
  have hr : 0 < r := by unfold r; positivity
  let U := fun z => ‖Z z‖^2
  have nu : ∀ z, 0 ≤ U z := fun _ => sq_nonneg _
  let V := fun z => ∫ u in Metric.ball z (2*r), U u
  let S := {z : ℂ | ‖z‖ ≤ 1-4*r}
  have hs : T ≤ᵐ[bergman p] S := by
    filter_upwards [disk_interior hp] with z hz
    exact fun ht => interior_radius hz (hd z ht)
  have hi : IntegrableOn V S (bergman p) := bergman_average_int hp hu hr cu nu
  have hj : Integrable V ((bergman p).restrict T) :=
    Integrable.mono_measure hi (Measure.restrict_mono_ae hs)
  have hv : (∫ z in T, V z ∂bergman p) ≤ 8*π*r^2 * ∫ z, U z ∂bergman p :=
    (setIntegral_mono_set hi (Filter.Eventually.of_forall fun z =>
      integral_nonneg (fun _ => nu _)) hs).trans (bergman_average hp hu hr cu nu)
  let A := 3584000000000000*fracGap κ (exp X) θ
  have hg : 0 ≤ fracGap κ (exp X) θ := by unfold fracGap; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hj.const_mul (1/r^2)).const_mul A) ?_).trans ?_
  · filter_upwards [ae_restrict_mem mt, ae_restrict_of_ae (disk_interior hp)] with z ht hz
    exact h z ht hz
  rw [integral_const_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1/r^2)) ha).trans ?_
  have hn : 0 ≤ ∫ z, U z ∂bergman p := integral_nonneg nu
  rw [show 1/r^2 * (8*π*r^2 * ∫ z, U z ∂bergman p) = 8*π * ∫ z, U z ∂bergman p by field_simp; ring]
  unfold A rotationConstant
  change _ ≤ _ * ∫ z, U z ∂bergman p
  linarith only [mul_nonneg hg hn]

#print axioms average_control
end Helson

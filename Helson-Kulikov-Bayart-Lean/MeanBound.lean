import Change
import TestMean
noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

theorem recentered_test {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (ng : ∫ z, g z ∂bergman p = 1) {w : ℂ} (hw : ‖w‖ < 1)
    (F : ℂ → ℂ) (mF : Measurable F) (bF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) :
    ‖(∫ z, F (phi w z) ∂bergman p) - (∫ z, g z • F z ∂bergman p)‖ ≤ errorL1 p g w := by
  letI := bergman_probability hp
  let u := recentered p g w
  let G := fun z => F (phi w z)
  have mu : Measurable u := recentered_meas p mg w
  have iu : Integrable u (bergman p) := by
    by_contra h
    have hn : (∫ z, u z ∂bergman p) = 1 := recentered_mass hp g hw ng
    rw [integral_undef h] at hn
    norm_num at hn
  have mG : Measurable G := mF.comp (by unfold phi; fun_prop : Measurable (phi w))
  have bG : ∀ᵐ z ∂bergman p, ‖G z‖ ≤ 1 := by
    filter_upwards [disk_ae p] with z hz
    exact bF _ (phi_disk hw hz)
  have ic : Integrable (fun _ : ℂ => (1:ℝ)) (bergman p) := integrable_const _
  have iG : Integrable G (bergman p) := ic.mono' mG.aestronglyMeasurable bG
  have ih : Integrable (fun z => u z • G z) (bergman p) := by
    apply iu.norm.mono' (mu.smul mG).aestronglyMeasurable
    filter_upwards [bG] with z hz
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  rw [recentered_integral hp g hw]
  change ‖(∫ z, G z ∂bergman p) - (∫ z, u z • G z ∂bergman p)‖ ≤ _
  rw [← integral_sub iG ih]
  apply norm_integral_le_of_norm_le (iu.sub ic).abs
  filter_upwards [bG] with z hz
  change ‖G z - u z • G z‖ ≤ |u z - 1|
  rw [← norm_neg, neg_sub, show u z • G z - G z = (u z - 1) • G z by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hz

theorem meanTest_proved {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (ng : ∫ z, g z ∂bergman p = 1) {w : ℂ} (hw : ‖w‖ < 1) :
    meanTest p g w (errorL1 p g w) := by
  intro t
  have h := recentered_test hp g mg ng hw (fun z => shift w (turn t z))
    (by unfold shift turn; fun_prop)
    (fun z hz => shift_disk hw (by rwa [turn_norm]))
  simp only [Complex.real_smul, shifted_mean hp hw t] at h
  exact h

#print axioms recentered_test
#print axioms meanTest_proved
end Helson

import CayleySmooth
import CayleyArea
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

theorem cay_weight {z : ℂ} (h : 0 < z.re) :
    ‖cayD z‖^2 * tauWeight (cay z) = (1/z.re^2)/(4*π) := by
  have hp : 0 < ‖cayD z‖ := norm_pos_iff.mpr (div_ne_zero (by norm_num)
    (pow_ne_zero _ (cay_ne h)))
  rw [tauWeight,cay_balance (cay_ne h)]
  field_simp
  ring

theorem cay_density {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) {z : ℂ} (h : 0 < z.re) :
    √(planeEnergy (cayPull g) z)/z.re =
      2*√π*(‖cayD z‖^2 * (√(planeEnergy g (cay z))*√(tauWeight (cay z)))) := by
  have ht : 0 ≤ tauWeight (cay z) := by unfold tauWeight; positivity
  have he : 0 ≤ planeEnergy g (cay z) := by unfold planeEnergy; positivity
  have eq := cay_weight h
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt (by unfold planeEnergy; positivity),cay_energy cg h,
    mul_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,mul_pow,mul_pow,Real.sq_sqrt he,
    Real.sq_sqrt ht]
  calc
    _ = 4*π*‖cayD z‖^2*planeEnergy g (cay z)*((1/z.re^2)/(4*π)) := by
      field_simp
      ring
    _ = _ := by rw [← eq]; ring

#print axioms cay_weight
#print axioms cay_density
end Helson

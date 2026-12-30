import LevelOrder
import CompactDensity
import RealMean
import LayerBergman

noncomputable section
namespace Helson
open MeasureTheory

theorem weighted_integrable {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g) :
    Integrable (fun z => diskV p z * g z * tauWeight z) diskArea :=
  (tau_of_bergman hp g (fun z => diskV p z * g z)
    (disk_cont_integrable hp cg.continuousOn) (fun _ => rfl)).1

theorem mass_pos_of_majorant {p : ℝ} (hp : 1 < p) {g f : ℂ → ℝ} (cg : Continuous g)
    (ng : ∫ z, g z ∂bergman p = 1) (cf : Continuous f) (h : ∀ z, g z ≤ f z) :
    0 < ∫ z, f z ∂bergman p := by
  have hm := integral_mono (disk_cont_integrable hp cg.continuousOn)
    (disk_cont_integrable hp cf.continuousOn) h
  rw [ng] at hm
  exact zero_lt_one.trans_le hm

theorem normalized_majorant {p : ℝ} {f : ℂ → ℝ} (hf : 0 < ∫ z, f z ∂bergman p) :
    (∫ z, f z / (∫ x, f x ∂bergman p) ∂bergman p) = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, mul_inv_cancel₀ hf.ne']

#print axioms weighted_integrable
#print axioms mass_pos_of_majorant
#print axioms normalized_majorant
end Helson

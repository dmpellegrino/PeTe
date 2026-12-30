import Tilt63
noncomputable section
namespace Helson
open MeasureTheory Real

theorem tilt_meas63 (n : ℕ) (b t : ℝ) : Measurable (tilt63 (n := n) b t) := by
  unfold tilt63
  fun_prop

theorem tilt_bound63 {n : ℕ} {b t c : ℝ} (hb : 1 < b) (hl : b ≤ t) (hu : t ≤ c)
    (y : Fin n → ℂ) (hy : ∀ j, ‖y j‖ < 1) :
    ‖tilt63 b t y‖ ≤ ((c-1)/(b-1))^n := by
  rw [tilt63,norm_prod]
  calc
    _ ≤ ∏ _j : Fin n, (c-1)/(b-1) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro j _
      have h : 0 ≤ 1-‖y j‖^2 := by nlinarith [hy j,norm_nonneg (y j)]
      have h1 : 0 ≤ (t-1)/(b-1) := div_nonneg (by linarith) (by linarith)
      rw [Real.norm_of_nonneg (mul_nonneg h1 (rpow_nonneg h _))]
      exact (mul_le_of_le_one_right h1 (rpow_le_one h (by linarith [sq_nonneg ‖y j‖])
        (sub_nonneg.mpr hl))).trans
        (div_le_div_of_nonneg_right (sub_le_sub_right hu _) (sub_nonneg.mpr hb.le))
    _ = _ := by simp [div_pow]

#print axioms tilt_bound63
#print axioms tilt_meas63
end Helson

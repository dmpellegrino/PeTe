import RescaleLevels
import PositiveScale

noncomputable section
namespace Helson
open MeasureTheory

theorem order_by_approximation {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ}
    (cg : Continuous g) (ng : ∫ x, g x ∂bergman p = 1)
    (approximation : ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ f : ℂ → ℝ,
      Continuous f ∧ (∀ z, g z ≤ f z ∧ f z ≤ g z + a) ∧
        ClosedLevelMonotone p (fun z => diskV p z * (f z / (∫ x, f x ∂bergman p)))) :
    LevelMonotone p (fun z => diskV p z * g z) := by
  apply order_of_small_errors
  intro x y hx hxy hY a ha ha' hax
  obtain ⟨f,cf,hs,ho⟩ := approximation a ha ha'
  have hm := mass_pos_of_majorant hp cg ng cf (fun z => (hs z).1)
  let u := fun z => diskV p z * g z
  let v := fun z => diskV p z * f z
  have hv : ClosedLevelMonotone p v := by
    apply undo_level_scale hm
    simpa only [v, mul_div_assoc] using ho
  have hcomp (z : ℂ) (hz : ‖z‖ < 1) : u z ≤ v z ∧ v z ≤ u z + a := by
    have hp0 := (diskV_pos p hz).le
    have hb : diskV p z ≤ 1 :=
      Real.rpow_le_one (by nlinarith [norm_nonneg z]) (sub_le_self _ (sq_nonneg _)) (by linarith)
    refine ⟨mul_le_mul_of_nonneg_left (hs z).1 hp0, ?_⟩
    exact (mul_le_mul_of_nonneg_left (hs z).2 hp0).trans
      (by rw [mul_add]; exact add_le_add le_rfl (mul_le_of_le_one_left ha.le hb))
  have mu : Measurable u := by unfold u diskV; fun_prop
  have mv : Measurable v := by unfold v diskV; fun_prop
  obtain ⟨z,hz,hyz⟩ := hY
  have hy := hx.trans hxy
  have hx' : 0 < x+2*a := by positivity
  obtain ⟨hl,hr⟩ := layer_sandwich mu mv (weighted_integrable hp cg)
    (weighted_integrable hp cf) hx hy ha hcomp
  have h := hv (x+2*a) y hx' hax ⟨z,hz,hyz.trans_le (hcomp z hz).1⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) (Real.rpow_nonneg hy.le _)).trans
    (h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr) (Real.rpow_nonneg hx'.le _)))

#print axioms order_by_approximation
end Helson

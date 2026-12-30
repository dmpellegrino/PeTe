import PolynomialData

noncomputable section
namespace Helson
open MeasureTheory Finset

theorem ent_fiber_ae {Y : Type*} [MeasurableSpace Y] {η : Measure Y}
    (a v : ℝ) (b w : Y → ℝ) (hv : v ≠ 0) (hw : ∀ᵐ y ∂η, w y ≠ 0)
    (hb : Integrable b η) (hn : ∫ y, b y ∂η = 1)
    (hi : Integrable (fun y => ent (b y) (w y)) η) :
    (∫ y, ent (a*b y) (v*w y) ∂η) = ent a v + a * ∫ y, ent (b y) (w y) ∂η := by
  have he : (fun y => ent (a*b y) (v*w y)) =ᵐ[η]
      (fun y => b y * ent a v + a * ent (b y) (w y)) := by
    filter_upwards [hw] with y hy
    exact ent_split a (b y) v (w y) hv hy
  rw [integral_congr_ae he, integral_add (hb.mul_const _) (hi.const_mul _),
    integral_mul_const, integral_const_mul, hn, one_mul]

theorem ent_zero_fiber {Y : Type*} [MeasurableSpace Y] {η : Measure Y}
    (f w : Y → ℝ) (hf : ∀ y, 0 ≤ f y) (hi : Integrable f η) (hn : ∫ y, f y ∂η = 0) :
    (∫ y, ent (f y) (w y) ∂η) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (f := f) hf hi).mp hn
  have he : (fun y => ent (f y) (w y)) =ᵐ[η] (fun _ => (0:ℝ)) := by
    filter_upwards [hz] with y hy
    simp [ent, hy]
  rw [integral_congr_ae he, integral_zero]

theorem joint_ent_integrable {n : ℕ} {p : ℝ} (hp : 1 < p)
    {q : (Fin n → ℂ) → ℝ} (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) :
    Integrable (fun y => ent (q y) (∏ j, diskV p (y j))) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  apply ent_integrable cq.measurable hq (joint_bdd hp cq)
    (product_log_integrable n hp (disk_log_integrable hp))
  filter_upwards [interior_ae n hp] with y hy
  exact prod_pos (fun j _ => diskV_pos p (hy j))

#print axioms ent_fiber_ae
#print axioms ent_zero_fiber
#print axioms joint_ent_integrable
end Helson

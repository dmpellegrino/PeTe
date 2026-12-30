import Gauss
import CommonSpin
import MeanBound
import ScaleMajorant

noncomputable section
namespace Helson
open MeasureTheory Finset
open scoped Real

variable {n : ℕ} {p : ℝ}

def radii (w : Fin n → ℂ) (j : Fin n) := ‖w j‖^2
def diskK (w : Fin n → ℂ) (j : Fin n) := (1-‖w j‖^2)⁻¹

theorem diskK_ge {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ < 1) (j : Fin n) :
    1 ≤ diskK w j := by
  exact (one_le_inv₀ (by nlinarith [hw j, norm_nonneg (w j)] : 0 < 1-‖w j‖^2)).mpr
    (by linarith [sq_nonneg ‖w j‖])

theorem disk_rank {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ < 1) :
    ∃! R : ℝ, 1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 :=
  scale_unique _ _ (fun j => sq_nonneg ‖w j‖) (fun j => zero_le_one.trans (diskK_ge hw j))

theorem product_gap (hp : 1 < p) (g : Fin n → ℂ → ℝ)
    (mg : ∀ j, Measurable (g j)) (ng : ∀ j, ∫ z, g j z ∂bergman p = 1)
    (hg : ∀ j z, 0 ≤ g j z) (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1)
    {D : ℝ} (budget : ∑ j, (errorL1 p (g j) (w j))^2 / 2 ≤ D)
    {t : ℝ} (ht : |t| ≤ π) :
    ∏ j, affinity p (g j) t ≤ Real.exp D *
      Real.exp (-(1/80)*scale (radii w) (diskK w) (t^2)) := by
  rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]
  refine product_affinity (fun j => affinity p (g j) t) (radii w) (diskK w)
    (fun j => (errorL1 p (g j) (w j))^2/2) (C := 1) (L := D) (s := t^2) (c := 1/80)
    (fun j => affinity_nonneg _ _ _) ?_ (by simpa using budget) |>.trans (by rw [one_mul]; exact le_rfl)
  intro j
  have h := gap_from_mean p (g j) (mg j) (ng j) (hg j) (hw j) ht
    (meanTest_proved hp (g j) (mg j) (ng j) (hw j))
  apply le_trans _ h
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by unfold radii; positivity)
  apply min_le_min le_rfl
  have hK := diskK_ge hw j
  change t^2 * diskK w j ≤ (diskK w j)^2 * t^2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg t)

theorem common_overlap_bound (hp : 1 < p) (g : Fin n → ℂ → ℝ)
    (mg : ∀ j, Measurable (g j)) (ng : ∀ j, ∫ z, g j z ∂bergman p = 1)
    (hg : ∀ j z, 0 ≤ g j z) (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1)
    {D R : ℝ} (budget : ∑ j, (errorL1 p (g j) (w j))^2 / 2 ≤ D)
    (hr : 1 ≤ R) (eq : scale (radii w) (diskK w) (1/R) = (Real.log R)^4) :
    Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp D := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hl := Real.log_nonneg hr
  have ha : 0 < cutoff R := by unfold cutoff; positivity
  let G := fun t : ℝ => Real.sqrt (cutoff R) * Real.exp (-(cutoff R/1280)*t^2) + Real.exp 4
  have hi : IntegrableOn G (Set.Icc (-π) π) volume := gauss_integrable ha
  have h : (∫ t in Set.Icc (-π) π, Real.sqrt (cutoff R) * ∏ j, affinity p (g j) t)
      ≤ ∫ t in Set.Icc (-π) π, Real.exp D * G t := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
      mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun j _ => affinity_nonneg _ _ _))
      (Integrable.const_mul hi _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hb := product_gap hp g mg ng hg w hw budget (abs_le.mpr ht)
    have hc := scale_majorant (radii w) (diskK w) (fun j => sq_nonneg ‖w j‖)
      (fun j => zero_le_one.trans (diskK_ge hw j)) hr eq t
    refine (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg (cutoff R))).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos D).le
  rw [integral_const_mul, integral_const_mul] at h
  rw [common_factor hp g mg ng hg, ← mul_div_assoc]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*π)).trans ?_
  rw [mul_div_assoc, mul_comm 80]
  exact mul_le_mul_of_nonneg_left (gauss_average ha) (Real.exp_pos _).le

#print axioms diskK_ge
#print axioms disk_rank
#print axioms product_gap
#print axioms common_overlap_bound
end Helson

import FarmerJohnson.ZZZZZWeightedCubeMetricBridge
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Simultaneous horizontal and vertical dilation of normed-space maps.
It preserves both Lipschitz constants and the summing norm, allowing
failure witnesses with arbitrarily small bounded ranges. -/
noncomputable section
open scoped NNReal BigOperators ENNReal ContDiff
namespace FarmerJohnson.Mollification
open Summing

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def dilate (r : ℝ) (f : G → V) (x : G) : V := r • f (r⁻¹ • x)

theorem dilate_smooth (r : ℝ) (f : G → V) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dilate r f) := by
  exact contDiff_const.smul (hf.comp (contDiff_const.smul contDiff_id))

theorem dilate_bound (r : ℝ) (hr : 0 < r) (f : G → V) (B : ℝ)
    (hB : ∀ x, ‖f x‖ ≤ B) (x : G) : ‖dilate r f x‖ ≤ r * B := by
  rw [dilate,norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (hB _) hr.le

theorem dilate_lipschitz (r : ℝ) (hr : 0 < r) (f : G → V) (L : ℝ≥0)
    (hf : LipschitzWith L f) : LipschitzWith L (dilate r f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dilate,dilate,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  calc
    _ ≤ r * ((L:ℝ) * dist (r⁻¹ • x) (r⁻¹ • y)) :=
      mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hf.dist_le_mul _ _) hr.le
    _ = (L:ℝ) * dist x y := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        dist_eq_norm]
      field_simp

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem poweredDenominator_scaled_le {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r)
    (u v : ι → G) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 0 < p) :
    poweredDenominator (fun i => r • u i) (fun i => r • v i) w p ≤
      r^p * poweredDenominator u v w p := by
  unfold poweredDenominator
  apply csSup_le (scalarValues_nonempty _ _ _ _ _)
  rintro _ ⟨g,rfl⟩
  let h : G → ℝ := fun x => r⁻¹ * g.val (r • x)
  have hh : LipschitzWith 1 h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul,Real.dist_eq]
    change |r⁻¹ * g.val (r • x) - r⁻¹ * g.val (r • y)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ r⁻¹ * dist (r • x) (r • y) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hr.le)
        simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using g.property.dist_le_mul _ _
      _ = dist x y := by
        rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,dist_eq_norm]
        field_simp
  change poweredScalarSum (fun i => r • u i) (fun i => r • v i) w p g.val ≤ _
  have heq : poweredScalarSum (fun i => r • u i) (fun i => r • v i) w p g.val =
      r^p * poweredScalarSum u v w p h := by
    unfold poweredScalarSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have H : |g.val (r • u i) - g.val (r • v i)| = r * |h (u i) - h (v i)| := by
      dsimp [h]
      rw [← mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr hr.le)]
      field_simp
    change w i * |g.val (r • u i) - g.val (r • v i)|^p =
      r^p * (w i * |h (u i) - h (v i)|^p)
    rw [H,Real.mul_rpow hr.le (abs_nonneg _)]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (le_csSup
    (scalarValues_bddAbove u v w hw p hp.le id (fun _ _ _ hh' => hh'))
    ⟨⟨h,hh⟩,rfl⟩) (Real.rpow_nonneg hr.le _)

theorem poweredNumerator_dilate_scaled {ι : Type*} [Fintype ι] (r : ℝ) (hr : 0 < r)
    (f : G → V) (u v : ι → G) (w : ι → ℝ) (p : ℝ) :
    poweredNumerator (dilate r f) (fun i => r • u i) (fun i => r • v i) w p =
      r^p * poweredNumerator f u v w p := by
  unfold poweredNumerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hcancel (x : G) : r⁻¹ • (r • x) = x := by rw [← mul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  simp only [dilate,hcancel]
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
  change w i * (r * ‖f (u i) - f (v i)‖)^p = r^p * (w i * dist (f (u i)) (f (v i))^p)
  rw [Real.mul_rpow hr.le (norm_nonneg _),← dist_eq_norm]
  ring

theorem admissible_of_dilate (r : ℝ) (hr : 0 < r) (f : G → V) (p C : ℝ)
    (hp : 0 < p) (hC : 0 ≤ C) (h : Admissible (dilate r f) p C) :
    Admissible f p C := by
  rw [admissible_iff_powered_rpow _ p C hp hC] at h ⊢
  intro k u v w hw
  have H := h k (fun i => r • u i) (fun i => r • v i) w hw
  change poweredNumerator (dilate r f) _ _ w p ≤ C^p * poweredDenominator _ _ w p at H
  rw [poweredNumerator_dilate_scaled r hr] at H
  have HH := H.trans (mul_le_mul_of_nonneg_left (poweredDenominator_scaled_le r hr u v w hw p hp)
    (Real.rpow_nonneg hC _))
  change poweredNumerator f u v w p ≤ C^p * poweredDenominator u v w p
  apply (mul_le_mul_left (Real.rpow_pos_of_pos hr p)).mp
  calc
    r^p * poweredNumerator f u v w p ≤ C^p * (r^p * poweredDenominator u v w p) := HH
    _ = r^p * (C^p * poweredDenominator u v w p) := by ring

theorem dilate_inverse (r : ℝ) (hr : 0 < r) (f : G → V) :
    dilate r⁻¹ (dilate r f) = f := by
  funext x
  simp [dilate,inv_inv,smul_smul,inv_mul_cancel₀ hr.ne']

theorem admissible_dilate_iff (r : ℝ) (hr : 0 < r) (f : G → V) (p C : ℝ)
    (hp : 0 < p) (hC : 0 ≤ C) :
    Admissible (dilate r f) p C ↔ Admissible f p C := by
  constructor
  · exact admissible_of_dilate r hr f p C hp hC
  · intro h
    apply admissible_of_dilate r⁻¹ (inv_pos.mpr hr) (dilate r f) p C hp hC
    simpa only [dilate_inverse r hr] using h

theorem piLExtended_dilate (r : ℝ) (hr : 0 < r) (f : G → V) (p : ℝ) (hp : 0 < p) :
    piLExtended (dilate r f) p = piLExtended f p := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨c,rfl⟩
    exact piLExtended_le_of_admissible _ p c.val c.property.1
      ((admissible_dilate_iff r hr f p c.val hp c.property.1).mpr c.property.2)
  · apply le_sInf
    rintro _ ⟨c,rfl⟩
    exact piLExtended_le_of_admissible _ p c.val c.property.1
      ((admissible_dilate_iff r hr f p c.val hp c.property.1).mp c.property.2)

#print axioms FarmerJohnson.Mollification.dilate_smooth
#print axioms FarmerJohnson.Mollification.dilate_bound
#print axioms FarmerJohnson.Mollification.dilate_lipschitz
#print axioms FarmerJohnson.Mollification.poweredDenominator_scaled_le
#print axioms FarmerJohnson.Mollification.poweredNumerator_dilate_scaled
#print axioms FarmerJohnson.Mollification.admissible_of_dilate
#print axioms FarmerJohnson.Mollification.dilate_inverse
#print axioms FarmerJohnson.Mollification.admissible_dilate_iff
#print axioms FarmerJohnson.Mollification.piLExtended_dilate
end FarmerJohnson.Mollification

import RosWeightedFrameReduction
import RosWeightedGeometricNetExistence
open Finset
namespace RosWeighted
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_bound_from_unit (T : E →L[ℝ] F) (B : ℝ)
    (h : ∀ u, ‖u‖ = 1 → ‖T u‖ ≤ B) :
    ∀ u, ‖T u‖ ≤ B*‖u‖ := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let x := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hh := h x hx
  dsimp [x] at hh
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul] at hh
  exact (div_le_iff₀ hn).mp hh

theorem lower_bound_from_unit (T : E →L[ℝ] F) (a : ℝ)
    (h : ∀ u, ‖u‖ = 1 → a ≤ ‖T u‖) :
    ∀ u, a*‖u‖ ≤ ‖T u‖ := by
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let x := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hh := h x hx
  dsimp [x] at hh
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul] at hh
  exact (le_div_iff₀ hn).mp hh

theorem frame_net_opNorm (D : Finset E) (r B : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) (hB : 0 ≤ B)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ D, ‖x-y‖ ≤ r)
    (T : E →L[ℝ] F) (hD : ∀ y ∈ D, ‖T y‖ ≤ B) :
    ‖T‖ ≤ B/(1-r) := by
  have hOp : ‖T‖ ≤ B + ‖T‖*r := by
    apply T.opNorm_le_bound (by positivity)
    apply norm_bound_from_unit
    intro u hu
    obtain ⟨y,hy,hd⟩ := hcover u hu.le
    have ht := norm_sub_norm_le (T u) (T y)
    rw [← map_sub] at ht
    have hdiff := (T.le_opNorm (u-y)).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    linarith [hD y hy]
  apply (le_div_iff₀ (by linarith)).2
  linarith

/-- Bounds on a constant-radius net imply two-sided bounds everywhere.
The lower net bound is relative to each net point's norm, so it applies
to ball nets produced by geometric_net directly. -/
theorem frame_net_two_sided (D : Finset E) (r a B : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hcover : ∀ x : E, ‖x‖ ≤ 1 → ∃ y ∈ D, ‖x-y‖ ≤ r)
    (T : E →L[ℝ] F) (hD : ∀ y ∈ D, a*‖y‖ ≤ ‖T y‖ ∧ ‖T y‖ ≤ B) :
    ∀ x, (a*(1-r)-B/(1-r)*r)*‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ B/(1-r)*‖x‖ := by
  have hOp := frame_net_opNorm D r B hr hr₁ hB hcover T (fun y hy => (hD y hy).2)
  have hlower : ∀ x, (a*(1-r)-B/(1-r)*r)*‖x‖ ≤ ‖T x‖ := by
    apply lower_bound_from_unit
    intro u hu
    obtain ⟨y,hy,hd⟩ := hcover u hu.le
    have hyNorm : 1-r ≤ ‖y‖ := by
      have ht := norm_sub_norm_le u y
      rw [hu] at ht
      linarith
    have hlow := (mul_le_mul_of_nonneg_left hyNorm ha).trans (hD y hy).1
    have hdiff := (T.le_opNorm (u-y)).trans
      (mul_le_mul hOp hd (norm_nonneg _) (div_nonneg hB (by linarith)))
    have ht := norm_sub_norm_le (T y) (T u)
    rw [norm_sub_rev (T y) (T u), ← map_sub] at ht
    linarith
  intro x
  exact ⟨hlower x,(T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))⟩

#print axioms frame_net_opNorm
#print axioms frame_net_two_sided
end
end RosWeighted

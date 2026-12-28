import FarmerJohnson.DRFrameDeduction
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-! Every nonzero finite-dimensional real normed space has a finite
family of unit-bounded functionals norming it within factor two. -/
noncomputable section
open Set Metric
open scoped BigOperators
namespace FarmerJohnson.DR

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finite_norming_family [FiniteDimensional ℝ X] [Nontrivial X] :
    ∃ k : ℕ, 0 < k ∧ ∃ L : Fin k → X →L[ℝ] ℝ,
      (∀ j, ‖L j‖ ≤ 1) ∧ ∀ x, ∃ j, ‖x‖ ≤ 2*|L j x| := by
  classical
  let T := {L : X →L[ℝ] ℝ // ‖L‖ ≤ 1}
  let U : T → Set X := fun L => {x | (1:ℝ)/2 < |L.val x|}
  have hU : ∀ L, IsOpen (U L) := by
    intro L
    exact isOpen_lt continuous_const (L.val.continuous.abs)
  have hcover : sphere (0:X) 1 ⊆ ⋃ L, U L := by
    intro x hx
    obtain ⟨L,hL,hLx⟩ := exists_dual_vector'' ℝ x
    have hx' : ‖x‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    refine mem_iUnion.mpr ⟨⟨L,hL⟩,?_⟩
    change (1:ℝ)/2 < |L x|
    rw [hLx,hx']
    norm_num
  obtain ⟨t,ht⟩ := (isCompact_sphere (0:X) 1).elim_finite_subcover U hU hcover
  have hnonzero (x : X) (hx : x ≠ 0) : ∃ j : t, ‖x‖ ≤ 2*|j.val.val x| := by
    let y := ‖x‖⁻¹ • x
    have hpos := norm_pos_iff.mpr hx
    have hy : y ∈ sphere (0:X) 1 := by
      rw [mem_sphere,dist_zero_right]
      dsimp only [y]
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),inv_mul_cancel₀ hpos.ne']
    obtain ⟨L,hL⟩ := mem_iUnion.mp (ht hy)
    obtain ⟨hLt,hLU⟩ := mem_iUnion.mp hL
    refine ⟨⟨L,hLt⟩,?_⟩
    change (1:ℝ)/2 < |L.val y| at hLU
    dsimp only [y] at hLU
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hpos.le)] at hLU
    have H := (lt_div_iff₀ hpos).mp (show (1:ℝ)/2 < |L.val x| / ‖x‖ from by
      simpa only [div_eq_mul_inv,mul_comm] using hLU)
    change ‖x‖ ≤ 2*|L.val x|
    linarith
  obtain ⟨x,hx⟩ := exists_ne (0:X)
  obtain ⟨j,_⟩ := hnonzero x hx
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, Fintype.card_pos_iff.mpr ⟨j⟩, fun i => (e.symm i).val.val,
    fun i => (e.symm i).val.property,?_⟩
  intro x
  by_cases h : x = 0
  · exact ⟨e j,by simp [h]⟩
  · obtain ⟨i,hi⟩ := hnonzero x h
    exact ⟨e i,by simpa only [Equiv.symm_apply_apply] using hi⟩

/-- Frames in a subspace remain valid in its ambient normed space. -/
theorem frame_of_submodule (W : Submodule ℝ X) (d b : ℝ) (hf : Frame (X := W) d b) :
    Frame (X := X) d b := by
  obtain ⟨k,w,x,hw,hw1,hstrong,hweak⟩ := hf
  refine ⟨k,w,fun i => (x i : X),hw,hw1,hstrong,?_⟩
  intro L hL
  let L' : W →L[ℝ] ℝ := L.comp W.subtypeL
  have hL' : ‖L'‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (L.le_opNorm z.val).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
  exact hweak L' hL'

#print axioms FarmerJohnson.DR.finite_norming_family
#print axioms FarmerJohnson.DR.frame_of_submodule
end FarmerJohnson.DR

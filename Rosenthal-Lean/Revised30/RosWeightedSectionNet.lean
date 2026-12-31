import RosWeightedGeomSharpMin
import RosWeightedFrameNet
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {n k : ℕ}
def sectionWeightMap (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := w i*x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
def sectionProductMap (w : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (PiLp p (fun _ : Fin n => ℝ) × EuclideanSpace ℝ (Fin n)) :=
  (((WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.toLinearMap)).prod
    (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap).comp (sectionWeightMap w))
theorem sectionProductMap_norm (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → ℝ) :
    ‖sectionProductMap p w x‖ = X p w x := by
  change max (RosComplex.lp p x) ‖(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm (sectionWeightMap w x)‖ = _
  unfold X
  congr 1
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply sum_congr rfl
  intro i hi
  change ‖w i*x i‖^2 = (w i*‖x i‖)^2
  rw [norm_mul,Real.norm_of_nonneg (hw i)]
theorem section_net_to_fits (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : ℝ) (hA : 0 < A) (D : Finset (EuclideanSpace ℝ (Fin k)))
    (hcover : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → ∃ y ∈ D, ‖x-y‖ ≤ 1/64)
    (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin n → ℝ))
    (hD : ∀ y ∈ D, (3/4)*A*‖y‖ ≤ X p w (T y) ∧ X p w (T y) ≤ (5/4)*A) :
    SectionFits p w 2 k := by
  let U := A⁻¹ • ((sectionProductMap p w).comp T).toContinuousLinearMap
  have hU (u : EuclideanSpace ℝ (Fin k)) : ‖U u‖ = A⁻¹*X p w (T u) := by
    change ‖A⁻¹ • sectionProductMap p w (T u)‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hA.le),sectionProductMap_norm p w hw]
  have hD' : ∀ y ∈ D, (3/4)*‖y‖ ≤ ‖U y‖ ∧ ‖U y‖ ≤ 5/4 := by
    intro y hy
    rw [hU]
    constructor
    · apply (le_inv_mul_iff₀ hA).2
      convert (hD y hy).1 using 1 <;> ring
    · apply (inv_mul_le_iff₀ hA).2
      convert (hD y hy).2 using 1 <;> ring
  have hh := frame_net_two_sided D (1/64) (3/4) (5/4) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hcover U hD'
  have hh' (u : EuclideanSpace ℝ (Fin k)) : (2/3)*‖u‖ ≤ ‖U u‖ ∧ ‖U u‖ ≤ (4/3)*‖u‖ := by
    obtain ⟨hlo,hup⟩ := hh u
    constructor
    · exact (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg u)).trans hlo
    · exact hup.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg u))
  let V := (3/(2*A)) • (T.comp (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap)
  refine ⟨V,?_⟩
  intro u
  let y := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm u
  have hyn : ‖y‖ = Real.sqrt (∑ i,u i^2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply sum_congr rfl
    intro i hi
    change ‖u i‖^2 = (u i)^2
    rw [Real.norm_eq_abs,sq_abs]
  have hnorm : X p w (V u) = (3/2)*‖U y‖ := by
    rw [hU,← sectionProductMap_norm p w hw,← sectionProductMap_norm p w hw]
    change ‖sectionProductMap p w ((3/(2*A)) • T y)‖ = _
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
    ring
  rw [hnorm,← hyn]
  obtain ⟨hlo,hup⟩ := hh' y
  constructor <;> linarith
#print axioms sectionProductMap_norm
#print axioms section_net_to_fits
end
end RosWeighted

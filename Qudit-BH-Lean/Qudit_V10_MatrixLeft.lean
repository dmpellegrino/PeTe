/- Normalized Hilbert-Schmidt column realization of left multiplication. -/
import Qudit_V10_Amplification
open scoped BigOperators InnerProductSpace
namespace QuditMatrixLeft
open QuditAmplification
noncomputable section
open Classical
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
abbrev H (κ : Type*) := Sum2 κ ℂ
def col (i : κ) : H κ := lp.single 2 i 1
def scale (κ : Type*) [Fintype κ] : ℂ := ((Real.sqrt (Fintype.card κ : ℝ))⁻¹ : ℝ)
def matrixHS (S : H κ →L[ℂ] H κ) : Sum2 (κ × κ) ℂ :=
  ⟨fun ij => scale κ * S (col ij.1) ij.2, memℓp_gen (Summable.of_finite)⟩
@[simp] theorem matrixHS_apply (S : H κ →L[ℂ] H κ) (i j : κ) :
    matrixHS S (i,j) = scale κ * S (col i) j := rfl
theorem matrixHS_row (S : H κ →L[ℂ] H κ) (i : κ) :
    row (matrixHS S) i = scale κ • S (col i) := by ext j; rfl

def leftMult (T : H κ →L[ℂ] H κ) : Sum2 (κ × κ) ℂ →L[ℂ] Sum2 (κ × κ) ℂ :=
  flatAmp T
theorem leftMult_matrixHS (T S : H κ →L[ℂ] H κ) :
    leftMult T (matrixHS S) = matrixHS (T.comp S) := by
  ext ⟨i,j⟩
  rw [leftMult, flatAmp_apply, matrixHS_row, map_smul, matrixHS_apply]
  rfl
theorem leftMult_norm [Nonempty κ] (T : H κ →L[ℂ] H κ) :
    ‖leftMult T‖ = ‖T‖ := flatAmp_norm_eq T
theorem leftMult_identity (T : H κ →L[ℂ] H κ) :
    leftMult T (matrixHS (1 : H κ →L[ℂ] H κ)) = matrixHS T := by
  rw [leftMult_matrixHS]
  congr 1
theorem scale_norm_sq [Nonempty κ] : ‖scale κ‖^2 = 1/(Fintype.card κ : ℝ) := by
  have h : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold scale
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.2 h)), inv_pow,
    Real.sq_sqrt h.le, one_div]
theorem matrixHS_norm_sq [Nonempty κ] (T : H κ →L[ℂ] H κ) :
    ‖matrixHS T‖^2 = (1/(Fintype.card κ : ℝ)) *
      ∑ i : κ, ∑ j : κ, ‖T (col i) j‖^2 := by
  rw [norm_sq_tsum, tsum_fintype]
  simp only [Fintype.sum_prod_type, matrixHS_apply, norm_mul, mul_pow, scale_norm_sq,
    Finset.mul_sum]
end
end QuditMatrixLeft
#print axioms QuditMatrixLeft.leftMult_matrixHS
#print axioms QuditMatrixLeft.leftMult_norm
#print axioms QuditMatrixLeft.leftMult_identity
#print axioms QuditMatrixLeft.matrixHS_norm_sq

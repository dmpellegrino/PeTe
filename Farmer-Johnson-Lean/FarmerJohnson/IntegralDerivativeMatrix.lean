import FarmerJohnson.GrothTrace
import FarmerJohnson.IntegralSphereApproximation
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Trace

/-! Coefficients of an actual Fréchet derivative into the weighted
graph target. The coefficient operator is recovered from its columns,
and its actual ℓ∞→ℓ₁ norm is bounded by 2 L/δ. -/
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace FarmerJohnson.IntegralBlock
open GrothTrace
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

def graphCoeffCLM (v : S → Fin d → ℝ) (δ : ℝ) :
    GraphTarget v δ →L[ℝ] PiLp 1 (fun _ : S => ℝ) :=
  (δ/2)⁻¹ • ((ContinuousLinearMap.fst ℝ _ _).comp (LinearMap.range (graphLinear v δ)).subtypeL)

theorem graphCoeffCLM_apply (v : S → Fin d → ℝ) (δ : ℝ) (z : GraphTarget v δ) :
    graphCoeffCLM v δ z = (δ/2)⁻¹ • z.val.1 := rfl

theorem graphCoeffCLM_norm_le (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (z : GraphTarget v δ) : ‖graphCoeffCLM v δ z‖ ≤ (2/δ)*‖z‖ := by
  rw [graphCoeffCLM_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (δ/2)⁻¹)]
  have h : ‖z.val.1‖ ≤ ‖z‖ := by
    change ‖z.val.1‖ ≤ ‖z.val‖
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hscale : (δ/2)⁻¹ = 2/δ := by field_simp
  rw [hscale]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def coeffMatrix {J : Type*} [Fintype J] [DecidableEq J] (C : (J → ℝ) →L[ℝ] PiLp 1 (fun _ : S => ℝ)) :
    Matrix S J ℝ := fun i j => C (Pi.single j 1) i

theorem coeffMatrix_apply {J : Type*} [Fintype J] [DecidableEq J]
    (C : (J → ℝ) →L[ℝ] PiLp 1 (fun _ : S => ℝ)) (i : S) (j : J) :
    coeffMatrix C i j = C (Pi.single j 1) i := rfl

theorem coeffMatrix_rowApply {J : Type*} [Fintype J] [DecidableEq J]
    (C : (J → ℝ) →L[ℝ] PiLp 1 (fun _ : S => ℝ)) (x : J → ℝ) (i : S) :
    rowApply (coeffMatrix C) x i = C x i := by
  have hx : (∑ j, x j • (Pi.single j (1:ℝ) : J → ℝ)) = x := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hC : C x = ∑ j, x j • C (Pi.single j 1) := by
    calc
      C x = C (∑ j, x j • (Pi.single j (1:ℝ) : J → ℝ)) := congrArg C hx.symm
      _ = _ := by simp [map_sum]
  rw [hC]
  unfold rowApply
  change (∑ j, coeffMatrix C i j * x j) = ((WithLp.linearEquiv 1 ℝ (S → ℝ)) (∑ j, x j • C (Pi.single j 1))) i
  rw [map_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeffMatrix_apply]
  change C (Pi.single j 1) i * x j = x j * C (Pi.single j 1) i
  ring

theorem coeffMatrix_operator_eq {J : Type*} [Fintype J] [DecidableEq J]
    (C : (J → ℝ) →L[ℝ] PiLp 1 (fun _ : S => ℝ)) :
    matrixOperator (coeffMatrix C) = C := by
  apply ContinuousLinearMap.ext
  intro x
  apply (WithLp.equiv 1 (S → ℝ)).injective
  funext i
  change rowApply (coeffMatrix C) x i = C x i
  exact coeffMatrix_rowApply C x i

def derivativeMatrix (v : S → Fin d → ℝ) (δ : ℝ)
    (A : (SignCube d → ℝ) →L[ℝ] GraphTarget v δ) : Matrix S (SignCube d) ℝ :=
  coeffMatrix ((graphCoeffCLM v δ).comp A)

theorem derivativeMatrix_norm_bound (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (A : (SignCube d → ℝ) →L[ℝ] GraphTarget v δ) (L : NNReal) (hA : ‖A‖ ≤ L) :
    ‖matrixOperator (derivativeMatrix v δ A)‖ ≤ 2*(L:ℝ)/δ := by
  let C : (SignCube d → ℝ) →L[ℝ] PiLp 1 (fun _ : S => ℝ) :=
    (graphCoeffCLM v δ).comp A
  have hC : matrixOperator (derivativeMatrix v δ A) = C := coeffMatrix_operator_eq C
  have hcoeff : ‖graphCoeffCLM v δ‖ ≤ 2/δ :=
    (graphCoeffCLM v δ).opNorm_le_bound (by positivity) (graphCoeffCLM_norm_le v δ hδ)
  calc
    ‖matrixOperator (derivativeMatrix v δ A)‖ = ‖C‖ := congrArg norm hC
    _ ≤ ‖graphCoeffCLM v δ‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2/δ)*(L:ℝ) := mul_le_mul hcoeff hA A.opNorm_nonneg (by positivity)
    _ = _ := by ring

/-- The manuscript bound at every actual Fréchet derivative of an
L-Lipschitz map into the weighted graph target, using its true norm. -/
theorem fderiv_matrix_norm_bound (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal) (hF : LipschitzWith L F)
    (x : SignCube d → ℝ) :
    ‖matrixOperator (derivativeMatrix v δ (fderiv ℝ F x))‖ ≤ 2*(L:ℝ)/δ :=
  derivativeMatrix_norm_bound v δ hδ _ L (norm_fderiv_le_of_lipschitz ℝ hF)

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graphCoeffCLM_apply
#print axioms FarmerJohnson.IntegralBlock.graphCoeffCLM_norm_le
#print axioms FarmerJohnson.IntegralBlock.coeffMatrix_apply
#print axioms FarmerJohnson.IntegralBlock.coeffMatrix_rowApply
#print axioms FarmerJohnson.IntegralBlock.coeffMatrix_operator_eq
#print axioms FarmerJohnson.IntegralBlock.derivativeMatrix_norm_bound
#print axioms FarmerJohnson.IntegralBlock.fderiv_matrix_norm_bound

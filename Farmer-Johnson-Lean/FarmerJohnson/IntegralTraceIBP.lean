import FarmerJohnson.IntegralRadialCutoff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Weighted trace identity by coordinatewise integration by parts. -/
open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ}

def traceField (Φ : L2Vec d → L2Vec d) (x : L2Vec d) : ℝ :=
  LinearMap.trace ℝ (L2Vec d) (fderiv ℝ Φ x).toLinearMap

theorem traceField_eq_sum (Φ : L2Vec d → L2Vec d) (x : L2Vec d) :
    traceField Φ x = ∑ i, fderiv ℝ Φ x (EuclideanSpace.single i 1) i := by
  rw [traceField,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change (EuclideanSpace.basisFun (Fin d) ℝ).repr
    (fderiv ℝ Φ x ((EuclideanSpace.basisFun (Fin d) ℝ) i)) i = _
  rw [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]

def traceCoord (i : Fin d) : L2Vec d →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin d => ℝ) i

theorem traceCoord_apply (i : Fin d) (x : L2Vec d) : traceCoord i x = x i := rfl

theorem fderiv_coord (Φ : L2Vec d → L2Vec d) (hΦ : Differentiable ℝ Φ)
    (x v : L2Vec d) (i : Fin d) :
    fderiv ℝ (fun x => Φ x i) x v = fderiv ℝ Φ x v i := by
  exact congrArg (fun A : L2Vec d →L[ℝ] ℝ => A v)
    ((traceCoord i).hasFDerivAt.comp x (hΦ x).hasFDerivAt).fderiv

theorem traceField_continuous (Φ : L2Vec d → L2Vec d) (hΦ : ContDiff ℝ 1 Φ) :
    Continuous (traceField Φ) := by
  have he : traceField Φ = fun x => ∑ i, fderiv ℝ Φ x (EuclideanSpace.single i 1) i :=
    funext (traceField_eq_sum Φ)
  rw [he]
  apply continuous_finset_sum
  intro i _
  exact (traceCoord i).continuous.comp
    ((hΦ.continuous_fderiv le_rfl).clm_apply continuous_const)

variable (μ : Measure (L2Vec d)) [Measure.IsAddHaarMeasure μ]

theorem weighted_trace_identity (Φ : L2Vec d → L2Vec d) (η w : L2Vec d → ℝ)
    (hΦ : ContDiff ℝ 1 Φ) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport η) (hgrad : ∀ x i,
      fderiv ℝ η x (EuclideanSpace.single i 1) = -w x * x i) :
    (∫ x, η x * traceField Φ x ∂μ) = ∫ x, w x * ⟪Φ x,x⟫ ∂μ := by
  let v (i : Fin d) : L2Vec d := EuclideanSpace.single i 1
  have hcont (i : Fin d) : Continuous (fun x => Φ x i) :=
    (traceCoord i).continuous.comp hΦ.continuous
  have hcont' (i : Fin d) : Continuous (fun x => fderiv ℝ Φ x (v i) i) :=
    (traceCoord i).continuous.comp ((hΦ.continuous_fderiv le_rfl).clm_apply continuous_const)
  have hfi (i : Fin d) : Integrable (fun x => η x * fderiv ℝ Φ x (v i) i) μ :=
    (hη.continuous.mul (hcont' i)).integrable_of_hasCompactSupport hc.mul_right
  have hgi (i : Fin d) : Integrable
      (fun x => fderiv ℝ η x (v i) * Φ x i) μ :=
    (((hη.continuous_fderiv le_rfl).clm_apply continuous_const).mul (hcont i)).integrable_of_hasCompactSupport
      (HasCompactSupport.fderiv_apply (𝕜 := ℝ) hc (v i)).mul_right
  have hfg (i : Fin d) : Integrable (fun x => η x * Φ x i) μ :=
    (hη.continuous.mul (hcont i)).integrable_of_hasCompactSupport hc.mul_right
  have heq (i : Fin d) :
      (∫ x, η x * fderiv ℝ Φ x (v i) i ∂μ) =
        -(∫ x, fderiv ℝ η x (v i) * Φ x i ∂μ) := by
    have hg : Differentiable ℝ (fun x => Φ x i) :=
      (traceCoord i).differentiable.comp (hΦ.differentiable le_rfl)
    have hf' : ∀ x, fderiv ℝ (fun x => Φ x i) x (v i) = fderiv ℝ Φ x (v i) i :=
      fun x => fderiv_coord Φ (hΦ.differentiable le_rfl) x (v i) i
    have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ)
      (v := v i) (hgi i) (by simpa only [hf'] using hfi i) (hfg i)
      (hη.differentiable le_rfl) hg
    simpa only [hf'] using H
  calc
    (∫ x, η x * traceField Φ x ∂μ)
        = ∫ x, ∑ i, η x * fderiv ℝ Φ x (v i) i ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [traceField_eq_sum,Finset.mul_sum]
    _ = ∑ i, ∫ x, η x * fderiv ℝ Φ x (v i) i ∂μ :=
      integral_finset_sum _ (fun i _ => hfi i)
    _ = ∑ i, -(∫ x, fderiv ℝ η x (v i) * Φ x i ∂μ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact heq i
    _ = -(∫ x, ∑ i, fderiv ℝ η x (v i) * Φ x i ∂μ) := by
      rw [Finset.sum_neg_distrib,integral_finset_sum _ (fun i _ => hgi i)]
    _ = ∫ x, w x * ⟪Φ x,x⟫ ∂μ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp only [v,hgrad,neg_mul,Finset.sum_neg_distrib,neg_neg]
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [star_trivial]
      change w x * x i * Φ x i = w x * (x i * Φ x i)
      ring

theorem traceField_id (x : L2Vec d) : traceField id x = (d:ℝ) := by
  rw [traceField_eq_sum,fderiv_id]
  simp [EuclideanSpace.single_apply]

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.traceField_eq_sum
#print axioms FarmerJohnson.IntegralBlock.traceCoord_apply
#print axioms FarmerJohnson.IntegralBlock.fderiv_coord
#print axioms FarmerJohnson.IntegralBlock.traceField_continuous
#print axioms FarmerJohnson.IntegralBlock.weighted_trace_identity
#print axioms FarmerJohnson.IntegralBlock.traceField_id

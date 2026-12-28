import APSS_TheoremAFiniteComplete
import APSS_GridOperatorBridge

open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem theoremA_std_coord_moment (d : ℕ) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun w : GSpace d => |w i|^r) (stdGaussianE d) ∧
      (∫ w : GSpace d, |w i|^r ∂stdGaussianE d) = (gaussianMomentFactor r)^r ∧
      (∫ w : GSpace d, w i ∂stdGaussianE d) = 0 := by
  let μ := stdGaussianE d
  let X : GSpace d → ℝ := fun w => w i
  have hm : Measurable X := by dsimp [X]; fun_prop
  have hl := stdGaussianE_coord_law d i
  have hG := weighted_gaussian hl 1
  have hi := integrable_rpow_abs_of_integrable_exp_mul one_ne_zero
    (hG.integrable_exp_mul 1) (hG.integrable_exp_mul (-1)) hr.le
  simp only [one_mul] at hi
  have hP : (∫ w, |X w|^r ∂μ) = (∫ x, |x|^r ∂gaussianReal 0 1) := by
    rw [← hl,integral_map hm.aemeasurable ((continuous_abs.measurable.pow_const r).aestronglyMeasurable)]
  have hc : (∫ w, X w ∂μ) = 0 := by
    calc
      _ = ∫ x, id x ∂μ.map X := (integral_map hm.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := by rw [show μ.map X = gaussianReal 0 1 from hl]; exact integral_id_gaussianReal
  refine ⟨hi,?_,hc⟩
  rw [hP,gaussianMomentFactor,← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hr.ne',Real.rpow_one]

theorem theoremB_qbelowp {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ),
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        C*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨C,hC,H⟩ := theoremA_finite_complete hq hqp
  let r := absorptionExponent p q
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr : 0 < r := by linarith
  let K := gaussianMomentFactor r
  have hK : 0 ≤ K := gaussianMomentFactor_nonneg _
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro m n _ _ A
  let μ := stdGaussianE (m*n)
  let Z : Fin m → Fin n → GSpace (m*n) → ℝ := fun i j w => w (finProdFinEquiv (i,j))
  have hm (i : Fin m) (j : Fin n) : Measurable (Z i j) := by dsimp [Z]; fun_prop
  have hind : iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ :=
    (stdGaussianE_coord_independent _).precomp finProdFinEquiv.injective
  have hi (i : Fin m) (j : Fin n) : Integrable (fun w => |Z i j w|^r) μ :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) hr).1
  have hZ (i : Fin m) (j : Fin n) : (∫ w, |Z i j w|^r ∂μ) ≤ K^r :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) hr).2.1.le
  have hc (i : Fin m) (j : Fin n) : (∫ w, Z i j w ∂μ) = 0 :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) hr).2.2
  have HA := H m n (GSpace (m*n)) μ A Z K hK hm hind hi hZ hc
  let F := fun w => matrixOperator p q (gaussianMatrix A w)
  have hF0 (w : GSpace (m*n)) : 0 ≤ F w := matrixOperator_nonneg (by linarith) (by linarith) _
  have hFi : Integrable F μ := gaussianMatrix_operator_integrable A (by linarith) hq.le
  have hmA (i : Fin m) (j : Fin n) : Measurable (fun w => gaussianMatrix A w i j) :=
    measurable_const.mul (hm i j)
  have hiA (i : Fin m) (j : Fin n) : Integrable (fun w => |gaussianMatrix A w i j|^r) μ := by
    change Integrable (fun w => |A i j*Z i j w|^r) μ
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hiF := matrixOperator_moment_integrable (by linarith : 0 < p) hq.le hr μ _ hmA hiA
  have hmF := matrixOperator_measurable (by linarith : 0<p) (by linarith : 0<q) _ hmA
  have HF := first_le_power_moment μ F r (by linarith) (Filter.Eventually.of_forall hF0) hFi hiF
  rw [← cross_lpNorm_power μ F hr hmF hF0] at HF
  exact HF.trans HA

#print axioms theoremA_std_coord_moment
#print axioms theoremB_qbelowp
end
end APSS

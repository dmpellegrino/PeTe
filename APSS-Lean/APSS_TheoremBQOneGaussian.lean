import APSS_TheoremBQBelowP
import APSS_TheoremBCrossingEndpoint
import APSS_PittQOne
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Gaussian upper estimate at q=1, from the endpoint of Theorem A. -/
theorem theoremB_qone_upper {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ),
      (∫ w, matrixOperator p 1 (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        C*(matrixDOne p 1 A + matrixDualOne (p/(p-1)) A) := by
  obtain ⟨C,hC,H⟩ := theoremA_qone hp
  let r := absorptionExponent p 1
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
  let F := fun w => matrixOperator p 1 (gaussianMatrix A w)
  have hF0 (w : GSpace (m*n)) : 0 ≤ F w := matrixOperator_nonneg (by linarith) (by norm_num) _
  have hFi : Integrable F μ := gaussianMatrix_operator_integrable A (by linarith) le_rfl
  have hmA (i : Fin m) (j : Fin n) : Measurable (fun w => gaussianMatrix A w i j) :=
    measurable_const.mul (hm i j)
  have hiA (i : Fin m) (j : Fin n) : Integrable (fun w => |gaussianMatrix A w i j|^r) μ := by
    change Integrable (fun w => |A i j*Z i j w|^r) μ
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hiF := matrixOperator_moment_integrable (by linarith : 0 < p) (le_rfl : (1:ℝ) ≤ 1) hr μ _ hmA hiA
  have hmF := matrixOperator_measurable (by linarith : 0<p) (by norm_num : (0:ℝ)<1) _ hmA
  have HF := first_le_power_moment μ F r (by linarith) (Filter.Eventually.of_forall hF0) hFi hiF
  rw [← cross_lpNorm_power μ F hr hmF hF0] at HF
  exact HF.trans HA

/-- Gaussian D₂ lower at q=1 by testing the transposed Gaussian matrix on
the all-ones cube vector, and Jensen in the dual output norm. -/
theorem theoremB_qone_D2_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 1 < p) :
    gaussianMomentFactor 1 * matrixDualOne (p/(p-1)) A ≤
      ∫ w, matrixOperator p 1 (gaussianMatrix A w) ∂stdGaussianE (m*n) := by
  classical
  let μ := stdGaussianE (m*n)
  let t := p/(p-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  let s : Fin n → ℝ := fun j=>Real.sqrt (∑ i, (A i j)^2)
  have hs (j : Fin n) : 0 ≤ s j := Real.sqrt_nonneg _
  have hD : matrixDualOne t A = (∑ j, (s j)^t)^(1/t) := by
    unfold matrixDualOne matrixDualTest
    simp only [one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [s]
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    congr 1
    ring
  obtain ⟨y,hy,he⟩ := finite_power_dual_attains s hpt.symm
  let X (j : Fin n) (z : GSpace (m*n)) := |∑ i, gaussianMatrix A z i j|
  have hXi (j : Fin n) : Integrable (X j) μ := by
    let g (i : Fin m) (z : GSpace (m*n)) := z (finProdFinEquiv (i,j))
    have hind : iIndepFun g μ := (stdGaussianE_coord_independent _).precomp
      (fun i k h=>congrArg Prod.fst (finProdFinEquiv.injective h))
    have hg (i : Fin m) : μ.map (g i) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
    have Hi := gaussian_weighted_power_integrable hind hg (fun i=>A i j) (p:=1) (by norm_num)
    simpa only [Real.rpow_one,X,gaussianMatrix,g] using Hi
  have hXe (j : Fin n) : (∫ z, X j z ∂μ) = gaussianMomentFactor 1*s j := by
    let g (i : Fin m) (z : GSpace (m*n)) := z (finProdFinEquiv (i,j))
    have hind : iIndepFun g μ := (stdGaussianE_coord_independent _).precomp
      (fun i k h=>congrArg Prod.fst (finProdFinEquiv.injective h))
    have hg (i : Fin m) : μ.map (g i) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
    have H := gaussian_weighted_power_integral hind hg (fun i=>A i j) 1 (by norm_num)
    simpa [gaussianMomentFactor,X,gaussianMatrix,g,s,mul_comm] using H
  let F := fun z=>∑ j, X j z*|y j|
  have hFi : Integrable F μ := integrable_finsetSum _ (fun j _=>(hXi j).mul_const _)
  let M := fun z=>matrixOperator p 1 (gaussianMatrix A z)
  have hMi : Integrable M μ := gaussianMatrix_operator_integrable A hpt.left_pos le_rfl
  have hdom (z : GSpace (m*n)) : F z ≤ M z := by
    have H := Real.inner_le_Lp_mul_Lq Finset.univ (fun j=>X j z) (fun j=>|y j|) hpt.symm
    have H1 : (∑ j, |y j|^p)^(1/p) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hy (by positivity : 0 ≤ 1/p)
    have H2 := pitt_qone_transpose_power (gaussianMatrix A z) hp (fun _=>1) (fun _=>by norm_num)
    simp only [mul_one] at H2
    have H3 := Real.rpow_le_rpow (by positivity) H2 (by positivity : 0 ≤ 1/t)
    change (∑ j, (X j z)^t)^(1/t) ≤ (M z^t)^(1/t) at H3
    rw [←Real.rpow_mul (matrixOperator_nonneg hpt.left_pos (by norm_num) _),
      mul_one_div_cancel hpt.right_pos.ne',Real.rpow_one] at H3
    simp only [abs_abs] at H
    simp only [show ∀ j, |X j z| = X j z from fun j=>abs_of_nonneg (abs_nonneg _)] at H
    exact H.trans ((mul_le_of_le_one_right (by positivity) H1).trans H3)
  have hFe : (∫ z, F z ∂μ) = gaussianMomentFactor 1 * (∑ j, s j*|y j|) := by
    dsimp [F]
    rw [integral_finsetSum _ (fun j _=>(hXi j).mul_const _),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_mul_const,hXe]
    ring
  have hL : matrixDualOne t A ≤ ∑ j, s j*|y j| := by
    simp_rw [abs_of_nonneg (hs _)] at he
    rw [hD,←he]
    exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (le_abs_self _) (hs j)
  exact (mul_le_mul_of_nonneg_left hL gaussianMomentFactor_one_pos.le).trans
    (hFe.symm.le.trans (integral_mono hFi hMi hdom))

/-- Complete q=1, p>1 two-sided Theorem B. -/
theorem theoremB_qone_two_sided {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ),
      gaussianMomentFactor 1*(matrixDOne p 1 A + matrixDualOne (p/(p-1)) A) ≤
        2*(∫ w, matrixOperator p 1 (gaussianMatrix A w) ∂stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p 1 (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        C*(matrixDOne p 1 A + matrixDualOne (p/(p-1)) A) := by
  obtain ⟨C,hC,H⟩ := theoremB_qone_upper hp
  refine ⟨C,hC,?_⟩
  intro m n _ _ A
  refine ⟨?_,H m n A⟩
  have H1 := theoremB_D1_lower A (p:=p) (q:=1) (by linarith) le_rfl
  have H2 := theoremB_qone_D2_lower A hp
  rw [pitt_DOne_grid_eq]
  linarith

#print axioms theoremB_qone_upper
#print axioms theoremB_qone_D2_lower
#print axioms theoremB_qone_two_sided
end
end APSS

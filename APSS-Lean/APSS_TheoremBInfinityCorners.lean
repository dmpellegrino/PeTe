import APSS_TheoremBInfinityInput
import APSS_TheoremAInfinityOne
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 700000

/-- The deterministic entry scale is dominated by the Gaussian entry mean. -/
theorem theoremB_entry_deterministic_lower {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    gaussianMomentFactor 1*theoremBEntryMax A ≤ theoremBEntryMean A := by
  have hγ := gaussianMomentFactor_one_pos
  rw [mul_comm]
  apply (le_div_iff₀ hγ).mp
  unfold theoremBEntryMax
  have hI : 0 ≤ theoremBEntryMean A := integral_nonneg fun z=>absMaxOn_nonneg _ _
  apply absMaxOn_le _ _ (div_nonneg hI hγ.le)
  intro ij _
  have hi := (theoremA_std_coord_moment (m*n) (finProdFinEquiv ij) (r:=1) (by norm_num))
  simp only [Real.rpow_one] at hi
  have hFi : Integrable (fun z=>|gaussianMatrix A z ij.1 ij.2|) (stdGaussianE (m*n)) := by
    simpa only [gaussianMatrix,abs_mul] using hi.1.const_mul (|A ij.1 ij.2|)
  have hdom (z : GSpace (m*n)) : |gaussianMatrix A z ij.1 ij.2| ≤ theoremBEntryMax (gaussianMatrix A z) :=
    abs_le_absMaxOn Finset.univ (fun ij : Fin m×Fin n=>gaussianMatrix A z ij.1 ij.2) (Finset.mem_univ ij)
  have H := integral_mono hFi (theoremB_entryMax_integrable A) hdom
  simp only [gaussianMatrix,abs_mul,integral_const_mul,hi.2.1] at H
  exact (le_div_iff₀ hγ).mpr H

/-- Fully quantitative corner p=1,q=∞: both square-function terms are the
deterministic entry maximum, and the extra term is its Gaussian expectation. -/
theorem theoremB_oneToInfinity_two_sided {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    (min (gaussianMomentFactor 1) 1/3)*(2*theoremBEntryMax A+theoremBEntryMean A) ≤
      (∫ z, matrixToInfinity 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixToInfinity 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      2*theoremBEntryMax A+theoremBEntryMean A := by
  rw [theoremB_oneToInfinity]
  have h0 : 0 ≤ theoremBEntryMax A := absMaxOn_nonneg _ _
  have h1 : 0 ≤ theoremBEntryMean A := integral_nonneg fun z=>absMaxOn_nonneg _ _
  have H := theoremB_entry_deterministic_lower A
  have H1 := (mul_le_mul_of_nonneg_right (min_le_left (gaussianMomentFactor 1) 1) h0).trans H
  have H2 := mul_le_mul_of_nonneg_right (min_le_right (gaussianMomentFactor 1) 1) h1
  constructor <;> linarith

/-- Cube→cube norm, as an actual supremum of finite cube tests. -/
def matrixInfinityToInfinity {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixCube n => absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j))

theorem matrixInfinityToInfinity_dual {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → ℝ) :
    matrixInfinityToInfinity A = matrixOperator 1 1 (fun j i=>A i j) := by
  rw [theoremB_small_input_operator hm _ (by norm_num) (by norm_num) le_rfl]
  let C := gridWeakColumnSup 1 (fun j i=>A i j)
  have hC : 0 ≤ C := gridWeakColumnSup_nonneg _ _ hm
  letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
  have H (x : MatrixCube n) : absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j) ≤ C := by
    apply absMaxOn_le _ _ hC
    intro i _
    calc
      _ ≤ ∑ j, |A i j*x.val j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A i j| := Finset.sum_le_sum fun j _=>by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (x.property j)
      _ ≤ C := by simpa only [Real.rpow_one,one_div,inv_one] using gridWeakColumnSup_test (fun j i=>A i j) 1 i
  have hB : BddAbove (Set.range fun x : MatrixCube n => absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j)) :=
    ⟨C,by rintro _ ⟨x,rfl⟩; exact H x⟩
  change matrixInfinityToInfinity A = C
  apply le_antisymm
  · unfold matrixInfinityToInfinity
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact H x)
  · letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    unfold C gridWeakColumnSup
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    simp only [Real.rpow_one,one_div,inv_one]
    let x : MatrixCube n := ⟨fun j=>gridSign (A i j),fun j=>le_of_eq (gridSign_abs _)⟩
    have hT : absMaxOn Finset.univ (fun k=>∑ j,A k j*x.val j) ≤ matrixInfinityToInfinity A :=
      le_csSup hB (Set.mem_range_self x)
    have he : ∑ j,A i j*x.val j = ∑ j,|A i j| := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [x]
      by_cases h : 0 ≤ A i j
      · simp [gridSign,h,abs_of_nonneg h]
      · simp [gridSign,h,abs_of_nonpos (le_of_lt (lt_of_not_ge h))]
    have HA := abs_le_absMaxOn Finset.univ (fun k=>∑ j,A k j*x.val j) (Finset.mem_univ i)
    rw [he] at HA
    exact (le_abs_self _).trans (HA.trans hT)

/-- B at p=q=∞ via exact finite-dimensional Gaussian transposition. -/
theorem theoremB_infinityToInfinity {m n : ℕ} (hd : 0 < m*n) (A : Fin m → Fin n → ℝ) :
    (theoremBLowerConstant/2)*theoremBPOneLowScale 1 (fun j i=>A i j) ≤
      (∫ z, matrixInfinityToInfinity (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixInfinityToInfinity (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      3*theoremBPOneLowScale 1 (fun j i=>A i j) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  rw [theoremB_gaussian_transpose_function A matrixInfinityToInfinity (matrixOperator 1 1)
    (fun M=>matrixInfinityToInfinity_dual hm M) (gaussianMatrix_operator_integrable _ (by norm_num) le_rfl)]
  exact theoremB_pone_subquadratic_exact (by rwa [mul_comm]) _ le_rfl (by norm_num)

theorem matrixCubeOperator_transpose {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    matrixCubeOperator A = matrixCubeOperator (fun j i=>A i j) := by
  have H {a b : ℕ} (M : Fin a → Fin b → ℝ) :
      matrixCubeOperator M ≤ matrixCubeOperator (fun j i=>M i j) := by
    letI : Nonempty (MatrixCube b) := ⟨matrixCubeZero b⟩
    unfold matrixCubeOperator
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let y : MatrixCube a := ⟨fun i=>gridSign (∑ j,M i j*x.val j),fun i=>le_of_eq (gridSign_abs _)⟩
    have H' := le_csSup (matrixCubeOperator_bdd (fun j i=>M i j)) (Set.mem_range_self y)
    have hE : (∑ i, |∑ j,M i j*x.val j|) = ∑ i, (∑ j,M i j*x.val j)*y.val i := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [y]
      by_cases h : 0 ≤ ∑ j,M i j*x.val j
      · simp [gridSign,h,abs_of_nonneg h]
      · simp [gridSign,h,abs_of_nonpos (le_of_lt (lt_of_not_ge h))]
    simp only [matrixTotalTest,matrixRowPower,Real.rpow_one] at H' ⊢
    rw [hE]
    calc
      _ = ∑ j,(∑ i,M i j*y.val i)*x.val j := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro i _
        ring
      _ ≤ ∑ j, |∑ i,M i j*y.val i| := Finset.sum_le_sum fun j _=>by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (x.property j)
      _ ≤ _ := H'
  exact le_antisymm (H A) (H (fun j i=>A i j))

theorem theoremB_cube_gaussian_memLp {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    MemLp (fun z=>matrixCubeOperator (gaussianMatrix A z)) 2 (stdGaussianE (m*n)) := by
  have hX (i : Fin m) (j : Fin n) : Measurable (fun z=>gaussianMatrix A z i j) := by unfold gaussianMatrix; fun_prop
  have hi (i : Fin m) (j : Fin n) : Integrable (fun z=>|gaussianMatrix A z i j|^(2:ℝ)) (stdGaussianE (m*n)) := by
    have H := (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) (r:=2) (by norm_num)).1
    simpa only [gaussianMatrix,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using H.const_mul (|A i j|^(2:ℝ))
  simpa using matrixCubeOperator_memLp (r:=2) (by norm_num) _ _ hX hi

theorem theoremB_cube_gaussian_D1_lower {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    gaussianMomentFactor 1*matrixDualOne 1 (fun j i=>A i j) ≤
      ∫ z,matrixCubeOperator (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let μ := stdGaussianE (m*n)
  let x : MatrixCube n := ⟨fun _=>1,by simp⟩
  let X (i : Fin m) (z : GSpace (m*n)) := |∑ j, gaussianMatrix A z i j*x.val j|
  let F := fun z=>∑ i,X i z
  have hi (i : Fin m) : Integrable (X i) μ := (theoremB_row_absolute_mean A x.val i).1
  have he (i : Fin m) : (∫ z,X i z ∂μ)=gaussianMomentFactor 1*rowSquare A x.val i :=
    (theoremB_row_absolute_mean A x.val i).2
  have hFi : Integrable F μ := integrable_finsetSum _ (fun i _=>hi i)
  have hFe : (∫ z,F z ∂μ)=gaussianMomentFactor 1*matrixDualOne 1 (fun j i=>A i j) := by
    dsimp [F]
    rw [integral_finsetSum _ (fun i _=>hi i)]
    simp_rw [he]
    unfold matrixDualOne matrixDualTest rowSquare
    simp [x,Real.sqrt_eq_rpow,Finset.mul_sum]
  rw [←hFe]
  have hDom (z : GSpace (m*n)) : F z ≤ matrixCubeOperator (gaussianMatrix A z) := by
    have H := le_csSup (matrixCubeOperator_bdd (gaussianMatrix A z)) (Set.mem_range_self x)
    simpa only [F,X,matrixCubeOperator,matrixTotalTest,matrixRowPower,Real.rpow_one] using H
  exact integral_mono hFi ((theoremB_cube_gaussian_memLp A).integrable (by norm_num)) hDom

/-- Two-sided B at p=∞,q=1: apply the quadratic moment theorem to the
actual cube operator, and both Gaussian first-moment square functions. -/
theorem theoremB_infinityOne :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (A : Fin m → Fin n → ℝ),
      gaussianMomentFactor 1*(matrixDualOne 1 (fun j i=>A i j)+matrixDualOne 1 A) ≤
        2*(∫ z,matrixCubeOperator (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z,matrixCubeOperator (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*(matrixDualOne 1 (fun j i=>A i j)+matrixDualOne 1 A) := by
  obtain ⟨C,hC,H⟩ := theoremA_infinity_one
  let K := gaussianMomentFactor 2
  have hK : 0 ≤ K := gaussianMomentFactor_nonneg _
  refine ⟨C*K,mul_nonneg hC hK,?_⟩
  intro m n _ _ A
  let μ := stdGaussianE (m*n)
  have hLp := theoremB_cube_gaussian_memLp A
  have h1 := theoremB_cube_gaussian_D1_lower A
  have h2 := theoremB_cube_gaussian_D1_lower (fun j i=>A i j)
  have hT := theoremB_gaussian_transpose_function A matrixCubeOperator matrixCubeOperator matrixCubeOperator_transpose
    ((theoremB_cube_gaussian_memLp (fun j i=>A i j)).integrable (by norm_num))
  rw [←hT] at h2
  refine ⟨by linarith,?_⟩
  let Z : Fin m → Fin n → GSpace (m*n) → ℝ := fun i j w => w (finProdFinEquiv (i,j))
  have hm (i : Fin m) (j : Fin n) : Measurable (Z i j) := by dsimp [Z]; fun_prop
  have hind : iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ :=
    (stdGaussianE_coord_independent _).precomp finProdFinEquiv.injective
  have hi (i : Fin m) (j : Fin n) : Integrable (fun w=>|Z i j w|^(2:ℝ)) μ :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) (by norm_num)).1
  have hZ (i : Fin m) (j : Fin n) : (∫ w,|Z i j w|^(2:ℝ) ∂μ) ≤ K^(2:ℝ) :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) (by norm_num)).2.1.le
  have hc (i : Fin m) (j : Fin n) : (∫ w,Z i j w ∂μ)=0 :=
    (theoremA_std_coord_moment _ (finProdFinEquiv (i,j)) (r:=2) (by norm_num)).2.2
  have HA := H m n (GSpace (m*n)) μ A Z K hK hm hind hi hZ hc
  let F := fun z=>matrixCubeOperator (gaussianMatrix A z)
  have hF0 (z : GSpace (m*n)) : 0 ≤ F z := matrixCubeOperator_nonneg _
  have hFi : Integrable F μ := hLp.integrable (by norm_num)
  have hF2 : Integrable (fun z=>F z^(2:ℝ)) μ := by
    simpa [F,μ,Real.norm_eq_abs,abs_of_nonneg (matrixCubeOperator_nonneg _)] using hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmF : Measurable F := matrixCubeOperator_measurable _ (fun i j=>measurable_const.mul (hm i j))
  have HF := first_le_power_moment μ F 2 (by norm_num) (Filter.Eventually.of_forall hF0) hFi hF2
  rw [←cross_lpNorm_power μ F (by norm_num : (0:ℝ)<2) hmF hF0] at HF
  norm_num only [ENNReal.ofReal_ofNat] at HF
  exact HF.trans HA

#print axioms theoremB_entry_deterministic_lower
#print axioms theoremB_oneToInfinity_two_sided
#print axioms matrixInfinityToInfinity_dual
#print axioms theoremB_infinityToInfinity
#print axioms matrixCubeOperator_transpose
#print axioms theoremB_cube_gaussian_memLp
#print axioms theoremB_cube_gaussian_D1_lower
#print axioms theoremB_infinityOne
end
end APSS

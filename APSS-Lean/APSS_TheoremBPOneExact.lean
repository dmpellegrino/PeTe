import APSS_TheoremBPOneGaussian
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- Exact D₂ at p=1: the square-function supremum with output norm ℓ∞,
testing against the dual unit ball of ℓq (the cube when q=1). -/
def theoremBPOneD2 {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun y : rectangleDualBall m q =>
    absMaxOn Finset.univ (fun j => rowSquare (fun j i=>A i j) y.val j))

theorem theoremBPOneD2_nonneg {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) :
    0 ≤ theoremBPOneD2 q A := by
  unfold theoremBPOneD2
  apply Real.sSup_nonneg
  rintro _ ⟨y,rfl⟩
  exact absMaxOn_nonneg _ _

/-- The actual D₂ endpoint lower estimate by Gaussian absolute first means. -/
theorem theoremBPOneD2_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {q : ℝ} (hq : 1 ≤ q) :
    gaussianMomentFactor 1*theoremBPOneD2 q A ≤
      ∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let μ := stdGaussianE (m*n)
  let F := fun z=>matrixOperator 1 q (gaussianMatrix A z)
  let γ := gaussianMomentFactor 1
  have hγ : 0 < γ := gaussianMomentFactor_one_pos
  have hFi : Integrable F μ := gaussianMatrix_operator_integrable A (by norm_num) hq
  have hF0 : 0 ≤ ∫ z,F z ∂μ := integral_nonneg fun z=>matrixOperator_nonneg (by norm_num) (by linarith) _
  have H (y : rectangleDualBall m q) (j : Fin n) :
      γ*rowSquare (fun j i=>A i j) y.val j ≤ ∫ z,F z ∂μ := by
    let e (i : Fin m) (z : GSpace (m*n)) := z (finProdFinEquiv (i,j))
    have hind : iIndepFun e μ := (stdGaussianE_coord_independent _).precomp
      (fun i k h=>congrArg Prod.fst (finProdFinEquiv.injective h))
    have he (i : Fin m) : μ.map (e i) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
    let X := fun z => |∑ i, A i j*y.val i*e i z|
    have hXi : Integrable X μ := by
      simpa only [Real.rpow_one,X] using
        (gaussian_weighted_power_integrable hind he (fun i=>A i j*y.val i) (p:=1) (by norm_num))
    have hXe : (∫ z,X z ∂μ) = γ*rowSquare (fun j i=>A i j) y.val j := by
      simpa [X,rowSquare,gaussianMomentFactor,γ,mul_comm] using
        (gaussian_weighted_power_integral hind he (fun i=>A i j*y.val i) 1 (by norm_num))
    have hdom (z : GSpace (m*n)) : X z ≤ F z := by
      have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
      have HH := rectangleDualBall_le hq (fun i=>gaussianMatrix A z i j) y
      have hEq : X z = |∑ i, gaussianMatrix A z i j*y.val i| := by
        dsimp [X,gaussianMatrix,e]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hEq]
      refine HH.trans ?_
      dsimp [F]
      rw [theoremB_small_input_operator hn _ (by norm_num) (by norm_num) hq]
      exact gridWeakColumnSup_test _ _ _
    rw [←hXe]
    exact integral_mono hXi hFi hdom
  have H' : theoremBPOneD2 q A ≤ (∫ z,F z ∂μ)/γ := by
    unfold theoremBPOneD2
    letI := rectangleDualBall_nonempty m hq
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨y,rfl⟩
    apply absMaxOn_le _ _ (div_nonneg hF0 hγ.le)
    intro j _
    rw [abs_of_nonneg (show 0 ≤ rowSquare (fun j i=>A i j) y.val j from Real.sqrt_nonneg _)]
    exact (le_div_iff₀ hγ).mpr (by simpa [mul_comm] using H y j)
  simpa [mul_comm] using (le_div_iff₀ hγ).mp H'

/-- Exact p=1 below-two scale, containing all three quantities of Theorem B. -/
def theoremBPOneLowScale {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup 1 q A+theoremBPOneD2 q A+rankedColumnNorm (2*q/(2-q)) A

theorem theoremB_pone_subquadratic_exact {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) :
    (theoremBLowerConstant/2)*theoremBPOneLowScale q A ≤
      (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      3*theoremBPOneLowScale q A := by
  obtain ⟨h1,h2⟩ := theoremB_pone_subquadratic_two_sided hd A hq hq2
  have hD2 := theoremBPOneD2_lower A hq
  have hD20 := theoremBPOneD2_nonneg q A
  have hc : theoremBLowerConstant ≤ gaussianMomentFactor 1 := by
    unfold theoremBLowerConstant
    have H := min_le_left (gaussianMomentFactor 1) gaussianMaxLowerConstant
    linarith [gaussianMomentFactor_one_pos]
  have h3 := (mul_le_mul_of_nonneg_right hc hD20).trans hD2
  have hD1 := gridSquareFunctionSup_nonneg A (p:=1) (q:=q) (by norm_num) (by linarith)
  unfold theoremBPOneLowScale
  constructor <;> linarith

/-- Exact p=1 crossing scale. -/
def theoremBPOneCrossScale {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup 1 q A+theoremBPOneD2 q A+theoremBEntryMean A

theorem theoremB_pone_crossing_exact {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    (min (gaussianMomentFactor 1) 1 / 3)*theoremBPOneCrossScale q A ≤
      (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      max (gaussianMomentFactor q) (3/gaussianMaxLowerConstant)*theoremBPOneCrossScale q A := by
  let c := min (gaussianMomentFactor 1) 1
  let C := max (gaussianMomentFactor q) (3/gaussianMaxLowerConstant)
  obtain ⟨h1,h2⟩ := theoremB_pone_crossing_two_sided hd A hq
  have hD2 := theoremBPOneD2_lower A (show 1 ≤ q by linarith)
  have hD20 := theoremBPOneD2_nonneg q A
  have h3 := (mul_le_mul_of_nonneg_right (min_le_left (gaussianMomentFactor 1) 1) hD20).trans hD2
  have hD1 := gridSquareFunctionSup_nonneg A (p:=1) (q:=q) (by norm_num) (by linarith)
  have hL : 0 ≤ theoremBEntryMean A := integral_nonneg fun z=>absMaxOn_nonneg _ _
  have hC : 0 ≤ C := (gaussianMomentFactor_nonneg q).trans (le_max_left _ _)
  have H1 := mul_le_mul_of_nonneg_right (le_max_left (gaussianMomentFactor q) (3/gaussianMaxLowerConstant)) hD1
  have H2 := mul_le_mul_of_nonneg_right (le_max_right (gaussianMomentFactor q) (3/gaussianMaxLowerConstant)) hL
  unfold theoremBPOneCrossScale
  constructor
  · linarith
  · linarith [mul_nonneg hC hD20]

#print axioms theoremBPOneD2_nonneg
#print axioms theoremBPOneD2_lower
#print axioms theoremB_pone_subquadratic_exact
#print axioms theoremB_pone_crossing_exact
end
end APSS

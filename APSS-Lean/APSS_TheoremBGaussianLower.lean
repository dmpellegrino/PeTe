import APSS_TheoremBDualEndpoints

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- The first absolute moment of a nondegenerate standard Gaussian is positive. -/
theorem gaussianMomentFactor_one_pos : 0 < gaussianMomentFactor 1 := by
  have H := integrable_rpow_abs_of_integrable_exp_mul (μ := gaussianReal 0 1)
    one_ne_zero (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1))
    (by norm_num : 0 ≤ (1:ℝ))
  have hi : Integrable (fun x:ℝ=>|x|) (gaussianReal 0 1) := by simpa only [Real.rpow_one] using H
  unfold gaussianMomentFactor
  simp only [one_div,inv_one,Real.rpow_one]
  apply (integral_pos_iff_support_of_nonneg (fun x=>abs_nonneg x) hi).mpr
  have hS : Function.support (fun x:ℝ => |x|) = {0}ᶜ := by ext x; simp [Function.support]
  rw [hS]
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _)]
  simp

/-- The row's first absolute Gaussian moment equals γ₁ times its
square-function value; integrability is included. -/
theorem theoremB_row_absolute_mean {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (i : Fin m) :
    let X := fun z : GSpace (m*n) => |∑ j, gaussianMatrix A z i j*x j|
    Integrable X (stdGaussianE (m*n)) ∧
      (∫ z, X z ∂stdGaussianE (m*n)) = gaussianMomentFactor 1*rowSquare A x i := by
  intro X
  let g := fun (i : Fin m) (j : Fin n) (z : GSpace (m*n)) => z (finProdFinEquiv (i,j))
  have hind : iIndepFun (g i) (stdGaussianE (m*n)) :=
    (stdGaussianE_coord_independent (m*n)).precomp
      (fun j k h=>congrArg Prod.snd (finProdFinEquiv.injective h))
  have hg : ∀ j, (stdGaussianE (m*n)).map (g i j) = gaussianReal 0 1 :=
    fun j=>stdGaussianE_coord_law (m*n) (finProdFinEquiv (i,j))
  have hi := gaussian_weighted_power_integrable hind hg (fun j => A i j*x j)
    (p := 1) (by norm_num)
  have he := gaussian_row_power_integral A x i hind hg 1 (by norm_num)
  simp only [Real.rpow_one] at hi he
  have hX : (fun z => |∑ j, A i j*x j*g i j z|) = X := by
    funext z
    dsimp [X,g,gaussianMatrix]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hX] at hi he
  refine ⟨hi,?_⟩
  simpa [gaussianMomentFactor,mul_comm] using he

/-- Jensen's inequality in dual form, giving the exact lower bound
γ₁ times the first square-function norm. This holds even for q=1. -/
theorem theoremB_D1_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    gaussianMomentFactor 1*gridSquareFunctionSup p q A ≤
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) := by
  classical
  let μ := stdGaussianE (m*n)
  let M := fun z => matrixOperator p q (gaussianMatrix A z)
  let γ := gaussianMomentFactor 1
  have hγ : 0 < γ := gaussianMomentFactor_one_pos
  have hq0 : 0 < q := by linarith
  have hM := gaussianMatrix_operator_integrable A hp hq
  have htest (x : Fin n → ℝ) (hx : ∑ j, |x j|^p ≤ 1) :
      γ*(∑ i, (rowSquare A x i)^q)^(1/q) ≤ ∫ z, M z ∂μ := by
    let s := rowSquare A x
    obtain ⟨y,hy⟩ := rectangleDualBall_attains hq s
    let y' : rectangleDualBall m q := ⟨fun i=>|y.val i|,by
      by_cases h : q=1
      · simpa [h] using y.property
      · simpa [h] using y.property⟩
    let X := fun i (z : GSpace (m*n)) => |∑ j, gaussianMatrix A z i j*x j|
    let F := fun z => ∑ i, X i z*|y.val i|
    have hXi (i : Fin m) : Integrable (X i) μ := (theoremB_row_absolute_mean A x i).1
    have hXe (i : Fin m) : (∫ z, X i z ∂μ) = γ*s i := (theoremB_row_absolute_mean A x i).2
    have hFi : Integrable F μ := integrable_finsetSum _ fun i _=>(hXi i).mul_const _
    have hdom (z : GSpace (m*n)) : F z ≤ M z := by
      have hF := rectangleDualBall_le hq (fun i=>X i z) y'
      have h0 : 0 ≤ F z := Finset.sum_nonneg fun i _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)
      change |F z| ≤ (∑ i, |X i z|^q)^(1/q) at hF
      rw [abs_of_nonneg h0] at hF
      simp only [X,abs_abs] at hF
      have H := matrixOperator_global hp hq0 (gaussianMatrix A z) x
      have hpow : (∑ j, |x j|^p)^(q/p) ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity : 0 ≤ ∑ j, |x j|^p) hx (by positivity : 0 ≤ q/p)
      have H' := H.trans (mul_le_of_le_one_right (Real.rpow_nonneg
        (matrixOperator_nonneg hp hq0 _) _) hpow)
      have HH := Real.rpow_le_rpow (by positivity) H' (by positivity : 0 ≤ 1/q)
      rw [←Real.rpow_mul (matrixOperator_nonneg hp hq0 _),mul_one_div_cancel hq0.ne',Real.rpow_one] at HH
      exact hF.trans HH
    have hFmean : (∫ z, F z ∂μ) = γ*(∑ i, s i*|y.val i|) := by
      dsimp [F]
      rw [integral_finsetSum _ (fun i _=>(hXi i).mul_const _),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_mul_const,hXe]
      ring
    calc
      _ ≤ γ*(∑ i, s i*|y.val i|) := by
        apply mul_le_mul_of_nonneg_left _ hγ.le
        have H : (∑ i, s i*y.val i) ≤ ∑ i, s i*|y.val i| :=
          Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)
        rw [hy] at H
        have hsabs (i : Fin m) : |s i| = s i := abs_of_nonneg (Real.sqrt_nonneg _)
        simp_rw [hsabs] at H
        exact H
      _ = _ := hFmean.symm
      _ ≤ _ := integral_mono hFi hM hdom
  have HH : gridSquareFunctionSup p q A ≤ (∫ z, M z ∂μ)/γ := by
    unfold gridSquareFunctionSup
    letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (le_div_iff₀ hγ).mpr (by rw [mul_comm]; exact htest x.val x.property)
  simpa [γ,M,μ,mul_comm] using (le_div_iff₀ hγ).mp HH

/-- Both square-function lower bounds, by exact Gaussian transposition. -/
theorem theoremB_D1D2_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    gaussianMomentFactor 1 * (gridSquareFunctionSup p q A+
      gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)) ≤
    2*(∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) := by
  have hpv : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have h1 := theoremB_D1_lower A hpv.left_pos hq.le
  have h2 := theoremB_D1_lower (fun j i=>A i j) hqv.right_pos hpv.symm.lt.le
  rw [←rankedFar_integral_transpose A hpv hqv] at h2
  linarith

#print axioms gaussianMomentFactor_one_pos
#print axioms theoremB_row_absolute_mean
#print axioms theoremB_D1_lower
#print axioms theoremB_D1D2_lower
end
end APSS

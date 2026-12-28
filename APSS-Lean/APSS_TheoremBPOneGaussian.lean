import APSS_TheoremBQOneGaussian
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Independent Gaussian signed column sums provide the weak rank lower
bound for q=p=1. No limiting argument in q is needed. -/
theorem theoremB_one_one_L_lower {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    gaussianMaxLowerConstant*rankedColumnNorm 2 A ≤
      ∫ z, matrixOperator 1 1 (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  classical
  let μ := stdGaussianE (m*n)
  let b : Fin n → ℝ := fun j => Real.sqrt (∑ i, (A i j)^2)
  have hb (j : Fin n) : 0 ≤ b j := Real.sqrt_nonneg _
  have hEq : rankedColumnNorm 2 A = weakRankValue b := by
    unfold rankedColumnNorm
    congr 1
    funext j
    simp [b,Real.sqrt_eq_rpow,sq_abs]
  rw [hEq]
  let F : GSpace (m*n) → ℝ := fun z=>matrixOperator 1 1 (gaussianMatrix A z)
  let e := fun (j : Fin n) (i : Fin m) (z : GSpace (m*n)) => z (finProdFinEquiv (i,j))
  have he (j : Fin n) (i : Fin m) : Measurable (e j i) := by dsimp [e]; fun_prop
  have hindE : iIndepFun (fun ji : Fin n × Fin m => e ji.1 ji.2) μ :=
    (stdGaussianE_coord_independent (m*n)).precomp
      (fun ji kj h=>Prod.ext (congrArg Prod.snd (finProdFinEquiv.injective h)) (congrArg Prod.fst (finProdFinEquiv.injective h)))
  have hindCol := independent_entries_independent_rows μ e he hindE
  let g : Fin n → GSpace (m*n) → ℝ := fun j z=>∑ i, (A i j/b j)*e j i z
  have hg (j : Fin n) : Measurable (g j) :=
    Finset.measurable_sum _ fun i _=>measurable_const.mul (he j i)
  have hind : iIndepFun g μ := hindCol.comp
    (fun j (z : Fin m → ℝ)=>∑ i, (A i j/b j)*z i)
    (fun j=>Finset.measurable_sum _ fun i _=>measurable_const.mul (measurable_pi_apply i))
  have hlaw (j : Fin n) (hj : 0 < b j) : μ.map (g j) = gaussianReal 0 1 := by
    have hi : iIndepFun (e j) μ := hindE.precomp (g := fun i=>(j,i))
      (fun i k h=>congrArg Prod.snd h)
    have hLaw (i : Fin m) : μ.map (e j i) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
    have H := gaussian_weighted_sum_map hi hLaw (fun i=>A i j/b j)
    dsimp only [g]
    rw [H]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_sum]
    change (∑ i, (A i j/b j)^2) = 1
    simp only [div_pow,← Finset.sum_div]
    have hs : (b j)^2 = ∑ i, (A i j)^2 := Real.sq_sqrt (by positivity)
    rw [← hs,div_self (by positivity)]
  have hF0 (z : GSpace (m*n)) : 0 ≤ F z := matrixOperator_nonneg (by norm_num) (by norm_num) _
  have hFi : Integrable F μ := gaussianMatrix_operator_integrable A (by norm_num) le_rfl
  have hdom (j : Fin n) (z : GSpace (m*n)) : b j*|g j z| ≤ F z := by
    by_cases hj : b j=0
    · rw [hj,zero_mul]; exact hF0 z
    have hbp : 0 < b j := lt_of_le_of_ne (hb j) (Ne.symm hj)
    have hG : b j*g j z = ∑ i, A i j*e j i z := by
      dsimp [g]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hbp.ne']
    have H : (∑ i, |gaussianMatrix A z i j|) ≤ F z := by
      let x : Fin n → ℝ := fun k=>if k=j then 1 else 0
      have hx : (∑ k, |x k|^(1:ℝ)) = 1 := by simp [x,apply_ite]
      have HH := matrixOperator_global (p:=1) (q:=1) (by norm_num) (by norm_num) (gaussianMatrix A z) x
      have E (i : Fin m) : ∑ k, gaussianMatrix A z i k*x k = gaussianMatrix A z i j := by simp [x,mul_ite]
      rw [hx] at HH
      simpa only [E,Real.rpow_one,div_self (one_ne_zero : (1:ℝ) ≠ 0),Real.one_rpow,mul_one] using HH
    rw [←abs_of_nonneg (hb j),←abs_mul,hG]
    exact (Finset.abs_sum_le_sum_abs _ _).trans H
  exact gaussian_weighted_rank_lower μ b hb g hg hind hlaw F hFi hF0 hdom

/-- The p=1 below-two endpoint has an absolute two-sided bound on D₁+L.
D₂ is a cube/output-maximum term and is dominated by L. -/
theorem theoremB_pone_subquadratic_two_sided {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) :
    theoremBLowerConstant*(gridSquareFunctionSup 1 q A+rankedColumnNorm (2*q/(2-q)) A) ≤
      (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gridSquareFunctionSup 1 q A+3*rankedColumnNorm (2*q/(2-q)) A := by
  refine ⟨?_,theoremB_pone_subquadratic hd A hq hq2⟩
  let E := ∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)
  let D := gridSquareFunctionSup 1 q A
  let L := rankedColumnNorm (2*q/(2-q)) A
  let c := min (gaussianMomentFactor 1) gaussianMaxLowerConstant
  have hE : 0 ≤ E := integral_nonneg (fun z=>matrixOperator_nonneg (by norm_num) (by linarith) _)
  have hD : 0 ≤ D := gridSquareFunctionSup_nonneg A (by norm_num) (by linarith)
  have hL : 0 ≤ L := weakRankValue_nonneg _
  have h1 : gaussianMomentFactor 1*D ≤ E := theoremB_D1_lower A (by norm_num) hq
  have h2 : gaussianMaxLowerConstant*L ≤ E := by
    rcases eq_or_lt_of_le hq with h | h
    · subst q
      norm_num [L,E]
      exact theoremB_one_one_L_lower A
    · exact theoremB_L_lower A (by norm_num) h hq2
  have h3 : c*D ≤ E := (mul_le_mul_of_nonneg_right (min_le_left _ _) hD).trans h1
  have h4 : c*L ≤ E := (mul_le_mul_of_nonneg_right (min_le_right _ _) hL).trans h2
  change (c/3)*(D+L) ≤ E
  linarith

/-- The p=1 crossing two-sided endpoint, with the exact entry expectation. -/
theorem theoremB_pone_crossing_two_sided {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 2 ≤ q) :
    min (gaussianMomentFactor 1) 1 / 2 *
      (gridSquareFunctionSup 1 q A+theoremBEntryMean A) ≤
      (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor q*gridSquareFunctionSup 1 q A+
        (3/gaussianMaxLowerConstant)*theoremBEntryMean A := by
  refine ⟨?_,theoremB_pone_crossing hd A hq⟩
  have hD := gridSquareFunctionSup_nonneg A (p:=1) (q:=q) (by norm_num) (by linarith)
  have hL : 0 ≤ theoremBEntryMean A := integral_nonneg fun z=>absMaxOn_nonneg _ _
  have h1 := theoremB_D1_lower A (p:=1) (q:=q) (by norm_num) (by linarith)
  have h2 := theoremB_entry_mean_lower A (p:=1) (q:=q) (by norm_num) (by linarith)
  have h3 := (mul_le_mul_of_nonneg_right (min_le_left (gaussianMomentFactor 1) 1) hD).trans h1
  have h4 : min (gaussianMomentFactor 1) 1 * theoremBEntryMean A ≤ _ :=
    (mul_le_mul_of_nonneg_right (min_le_right (gaussianMomentFactor 1) 1) hL).trans (by simpa using h2)
  linarith

#print axioms theoremB_one_one_L_lower
#print axioms theoremB_pone_subquadratic_two_sided
#print axioms theoremB_pone_crossing_two_sided
end
end APSS

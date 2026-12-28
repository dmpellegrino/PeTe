import APSS_TheoremBTwoSided

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 700000

/-- Gaussian entry maximum, the exact extra term in the crossing regime. -/
def theoremBEntryMax {m n : ℕ} (M : Fin m → Fin n → ℝ) : ℝ :=
  absMaxOn Finset.univ (fun ij : Fin m × Fin n => M ij.1 ij.2)
def theoremBEntryMean {m n : ℕ} (A : Fin m → Fin n → ℝ) : ℝ :=
  ∫ z, theoremBEntryMax (gaussianMatrix A z) ∂stdGaussianE (m*n)

theorem theoremB_entry_le_operator {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    theoremBEntryMax M ≤ matrixOperator p q M := by
  classical
  apply absMaxOn_le _ _ (matrixOperator_nonneg hp hq M)
  intro ij _
  let x : Fin n → ℝ := fun j => if j=ij.2 then 1 else 0
  have hx : ∑ j, |x j|^p = 1 := by simp [x,Real.zero_rpow hp.ne',apply_ite]
  have H := matrixOperator_global hp hq M x
  have E (i : Fin m) : ∑ j, M i j*x j=M i ij.2 := by simp [x,mul_ite]
  simp_rw [E,hx,Real.one_rpow,mul_one] at H
  have hsingle : |M ij.1 ij.2|^q ≤ ∑ i, |M i ij.2|^q :=
    Finset.single_le_sum (f := fun i=> |M i ij.2|^q) (fun i _=>by positivity) (Finset.mem_univ ij.1)
  have HH := Real.rpow_le_rpow (by positivity) (hsingle.trans H) (by positivity : 0 ≤ 1/q)
  rw [←Real.rpow_mul (abs_nonneg _),←Real.rpow_mul (matrixOperator_nonneg hp hq M),
    mul_one_div_cancel hq.ne',Real.rpow_one,Real.rpow_one] at HH
  exact HH

theorem theoremB_entryMax_integrable {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    Integrable (fun z => theoremBEntryMax (gaussianMatrix A z)) (stdGaussianE (m*n)) := by
  have hi := gaussianMatrix_operator_integrable A (p:=1) (q:=1) (by norm_num) (by norm_num)
  apply hi.mono' ((measurable_absMaxOn Finset.univ
    (fun ij : Fin m × Fin n => fun z => gaussianMatrix A z ij.1 ij.2)
    (fun ij => by unfold gaussianMatrix; fun_prop)).aestronglyMeasurable)
  filter_upwards [] with z
  simpa only [Real.norm_eq_abs,abs_of_nonneg (absMaxOn_nonneg _ _),theoremBEntryMax] using
    (theoremB_entry_le_operator (gaussianMatrix A z) (p:=1) (q:=1) (by norm_num) (by norm_num))

theorem theoremB_entry_mean_lower {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    theoremBEntryMean A ≤ ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n) :=
  integral_mono (theoremB_entryMax_integrable A) (gaussianMatrix_operator_integrable A hp hq)
    (fun z=>theoremB_entry_le_operator _ hp (by linarith))

/-- Ranking of deterministic coordinate maxima per column. -/
def theoremBColMax {m n : ℕ} (A : Fin m → Fin n → ℝ) (j : Fin n) : ℝ :=
  absMaxOn Finset.univ (fun i=>A i j)

/-- Weighted independent coordinates (one maximal entry in each column)
control the ranked column Lipschitz constants by the exact Gaussian entry mean. -/
theorem theoremB_colMax_rank_lower {m n : ℕ} (hm : 0 < m)
    (A : Fin m → Fin n → ℝ) :
    gaussianMaxLowerConstant*weakRankValue (theoremBColMax A) ≤ theoremBEntryMean A := by
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let μ := stdGaussianE (m*n)
  let b := theoremBColMax A
  have hb (j : Fin n) : 0 ≤ b j := absMaxOn_nonneg _ _
  choose i hi hEq using fun j : Fin n => absMaxOn_attained Finset.univ Finset.univ_nonempty (fun i=>A i j)
  let g (j : Fin n) (z : GSpace (m*n)) := z (finProdFinEquiv (i j,j))
  have hg (j : Fin n) : Measurable (g j) := by dsimp [g]; fun_prop
  have hind : iIndepFun g μ := (stdGaussianE_coord_independent (m*n)).precomp
    (fun j k h => congrArg Prod.snd (finProdFinEquiv.injective h))
  have hLaw (j : Fin n) : μ.map (g j) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
  let F := fun z => theoremBEntryMax (gaussianMatrix A z)
  have hdom (j : Fin n) (z : GSpace (m*n)) : b j*|g j z| ≤ F z := by
    have H := abs_le_absMaxOn Finset.univ
      (fun ij : Fin m × Fin n => gaussianMatrix A z ij.1 ij.2) (Finset.mem_univ (i j,j))
    change |A (i j) j * g j z| ≤ F z at H
    rw [abs_mul] at H
    simpa [b,theoremBColMax,← hEq j] using H
  exact gaussian_weighted_rank_lower μ b hb g hg hind (fun j _=>hLaw j) F
    (theoremB_entryMax_integrable A) (fun z=>absMaxOn_nonneg _ _) hdom

/-- For q≥2 the Lipschitz bound on a column is its deterministic maximal entry. -/
theorem theoremB_column_gaussian_crossing {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (j : Fin n) {q W : ℝ} (hq : 2 ≤ q) (hW : 0 < W)
    (hweak : theoremBColMax A j ≤ W) :
    let F := fun z : GSpace (m*n) => (∑ i, |gaussianMatrix A z i j|^q)^(1/q)
    LipschitzWith ⟨W,hW.le⟩ F ∧ Integrable F (stdGaussianE (m*n)) ∧
      (∫ z, F z ∂stdGaussianE (m*n)) ≤ gaussianMomentFactor q*(∑ i, |A i j|^q)^(1/q) := by
  intro F
  classical
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  let x : Fin n → ℝ := fun k=>if k=j then 1 else 0
  have E (z : GSpace (m*n)) : rectangleOutput q (gaussianMatrix A z) Finset.univ x = F z := by
    unfold rectangleOutput
    dsimp [F]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    simp [x,mul_ite]
  have hrow (i : Fin m) : rowSquare A x i = |A i j| := by
    simp [rowSquare,x,mul_ite,ite_pow,Real.sqrt_sq_eq_abs]
  obtain ⟨hi,he⟩ := rectangle_gaussian_fixed_mean A Finset.univ x hq1
  simp_rw [E] at hi he
  have H : rectangleSquareOutput q A Finset.univ x = (∑ i, |A i j|^q)^(1/q) := by
    simp [rectangleSquareOutput,hrow]
  rw [H] at he
  refine ⟨?_,hi,he⟩
  have henergy (y : rectangleDualBall m q) :
      (∑ i ∈ Finset.univ, ∑ k, (A i k)^2*(x k)^2*(y.val i)^2) ≤ W^2 := by
    have hq1 : q ≠ 1 := by linarith
    have hy : ∑ i, |y.val i|^(q/(q-1)) ≤ 1 := by simpa [hq1] using y.property
    have hy2 := powerBall_sum_sq_le_one (p := q/(q-1)) (by positivity)
      ((div_le_iff₀ (by linarith : 0 < q-1)).mpr (by linarith)) y.val hy
    calc
      _ = ∑ i, (A i j)^2*(y.val i)^2 := by
        apply Finset.sum_congr rfl; intro i _
        simp [x,ite_pow,mul_ite]
      _ ≤ ∑ i, W^2*(y.val i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have H := pow_le_pow_left₀ (abs_nonneg _) ((abs_le_absMaxOn Finset.univ (fun i => A i j) (Finset.mem_univ i)).trans hweak) 2
        rw [sq_abs] at H
        exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
      _ = W^2*(∑ i,(y.val i)^2) := by rw [Finset.mul_sum]
      _ ≤ W^2 := mul_le_of_le_one_right (sq_nonneg _) hy2
  have HL := rectangle_gaussian_lipschitz A Finset.univ x hq1 ⟨W,hW.le⟩ henergy
  simpa only [E] using HL

/-- Crossing upper endpoint p=1, using the ranked column Lipschitz maxima. -/
theorem theoremB_pone_crossing_rank {m n : ℕ} (hd : 0 < m*n) (A : Fin m → Fin n → ℝ)
    {q K : ℝ} (hq : 2 ≤ q) (hK : 0 < K)
    (hweak : weakRankValue (theoremBColMax A) ≤ K) :
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor q*gridWeakColumnSup q A+3*K := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hq1 : 1 ≤ q := by linarith
  let b := theoremBColMax A
  let e := gridSort b
  let L (j : Fin n) : ℝ≥0 := ⟨K/Real.sqrt (rankLog j.val),by positivity⟩
  let f : Fin n → GSpace (m*n) → ℝ := fun j z=> (∑ i, |gaussianMatrix A z i (e j)|^q)^(1/q)
  have hlog (j : Fin n) : 0 < rankLog j.val := by linarith [rank_lower j.val]
  have hL (j : Fin n) : 0 < L j := by
    change 0 < K/Real.sqrt (rankLog j.val)
    exact div_pos hK (Real.sqrt_pos.mpr (hlog j))
  have hbj (j : Fin n) : b (e j) ≤ (L j:ℝ) := by
    have H := (weakRank_rearrangement b (fun j=>absMaxOn_nonneg _ _)).2 j
    have HH := H.trans hweak
    change b (e j)*Real.sqrt (rankLog j.val) ≤ K at HH
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (hlog j))).mpr HH
  have HL (j : Fin n) := theoremB_column_gaussian_crossing A (e j) hq
    (show 0 < (L j:ℝ) from hL j) (hbj j)
  obtain ⟨hi,he⟩ := ranked_uncentered_maximum hd f L hL (fun j=>(HL j).1)
    hK (fun j=>by
      change (K/Real.sqrt (rankLog j.val))^2*rankLog j.val ≤ K^2
      rw [div_pow,Real.sq_sqrt (hlog j).le,div_mul_cancel₀ _ (hlog j).ne'])
    (fun j=>(HL j).2.2.trans (mul_le_mul_of_nonneg_left (gridWeakColumnSup_test A q (e j))
      (gaussianMomentFactor_nonneg q))) (fun j z=>by dsimp [f]; positivity)
  let F := Finset.univ.sup' Finset.univ_nonempty f
  have hdom (z : GSpace (m*n)) : matrixOperator 1 q (gaussianMatrix A z) ≤ F z := by
    rw [theoremB_small_input_operator hn _ (by norm_num) (by norm_num) hq1]
    unfold gridWeakColumnSup F
    rw [Finset.sup'_apply]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have H := Finset.le_sup' (fun k=> f k z) (Finset.mem_univ (e.symm j))
    simpa [f] using H
  exact (integral_mono (gaussianMatrix_operator_integrable A (by norm_num) hq1) hi hdom).trans he

/-- Full p=1, q≥2 estimate with the exact expected Gaussian entry maximum. -/
theorem theoremB_pone_crossing {m n : ℕ} (hd : 0 < m*n) (A : Fin m → Fin n → ℝ)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor q*gridSquareFunctionSup 1 q A+
        (3/gaussianMaxLowerConstant)*theoremBEntryMean A := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  have hc := gaussianMaxLowerConstant_pos
  have hweak := theoremB_colMax_rank_lower hm A
  rw [theoremB_crossing_D1 hn A (by norm_num) (by norm_num) hq]
  have hK : 0 ≤ weakRankValue (theoremBColMax A) := weakRankValue_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  have H := theoremB_pone_crossing_rank hd A hq (K := weakRankValue (theoremBColMax A)+ε/3)
    (by positivity) (by linarith)
  have HW : 3*weakRankValue (theoremBColMax A) ≤
      (3/gaussianMaxLowerConstant)*theoremBEntryMean A := by
    have h : weakRankValue (theoremBColMax A) ≤ theoremBEntryMean A/gaussianMaxLowerConstant :=
      (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hweak)
    linarith [mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3:ℝ)),
      show 3*(theoremBEntryMean A/gaussianMaxLowerConstant) =
        (3/gaussianMaxLowerConstant)*theoremBEntryMean A by ring]
  linarith

#print axioms theoremB_entry_le_operator
#print axioms theoremB_entryMax_integrable
#print axioms theoremB_entry_mean_lower
#print axioms theoremB_colMax_rank_lower
#print axioms theoremB_column_gaussian_crossing
#print axioms theoremB_pone_crossing_rank
#print axioms theoremB_pone_crossing
end
end APSS

import APSS_RankedFarBlocks
import APSS_RankedHomogeneous
import APSS_RankedNearConcrete
import APSS_SectionSquareFunctions
import APSS_RademacherTypeSmall

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- For 0<p≤1 and q≥1 the operator norm is exactly the largest column norm.
This includes the endpoint p=1. -/
theorem theoremB_small_input_operator {m n : ℕ} (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 1 ≤ q) :
    matrixOperator p q A = gridWeakColumnSup q A := by
  classical
  have hq0 : 0 < q := by linarith
  let C := gridWeakColumnSup q A
  have hC : 0 ≤ C := gridWeakColumnSup_nonneg A q hn
  apply le_antisymm
  · apply rectangle_operator_le_output_bound A hp hq0 hC
    intro x hx
    let z : Fin m → ℝ := fun i=>∑ j, A i j*x j
    obtain ⟨y,hy⟩ := rectangleDualBall_attains hq z
    have hsum : ∑ j, |x j| ≤ 1 := by
      refine (Finset.sum_le_sum fun j _=>?_).trans hx
      have H := matrixTest_abs_le_one hp (⟨x,hx⟩ : MatrixTestBall n p) j
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) H hp.le hp1
    rw [←hy]
    calc
      _ = ∑ j, x j*(∑ i, A i j*y.val i) := by
        dsimp [z]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ j, |x j| * |∑ i, A i j*y.val i| :=
        Finset.sum_le_sum fun j _=>by rw [←abs_mul]; exact le_abs_self _
      _ ≤ ∑ j, |x j| * C := Finset.sum_le_sum fun j _=>
        mul_le_mul_of_nonneg_left ((rectangleDualBall_le hq (fun i=>A i j) y).trans
          (gridWeakColumnSup_test A q j)) (abs_nonneg _)
      _ ≤ C := by
        rw [←Finset.sum_mul]
        exact mul_le_of_le_one_left hC hsum
  · unfold gridWeakColumnSup
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    let x : Fin n → ℝ := fun k => if k=j then 1 else 0
    have hx : (∑ k, |x k|^p) = 1 := by
      have H (k : Fin n) : |x k|^p = if k=j then 1 else 0 := by
        by_cases hh : k=j <;> simp [x,hh,Real.zero_rpow hp.ne']
      simp_rw [H]
      simp
    have H := matrixOperator_global hp hq0 A x
    have E (i : Fin m) : ∑ k, A i k*x k = A i j := by simp [x,mul_ite]
    simp_rw [E,hx,Real.one_rpow,mul_one] at H
    have H' := Real.rpow_le_rpow (by positivity) H (by positivity : 0 ≤ 1/q)
    rwa [←Real.rpow_mul (matrixOperator_nonneg hp hq0 A),mul_one_div_cancel hq0.ne',Real.rpow_one] at H'

/-- Exact crossing identity D₁ = max column ℓq for p≤2≤q. -/
theorem theoremB_crossing_D1 {m n : ℕ} (hn : 0 < n) (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    gridSquareFunctionSup p q A = gridWeakColumnSup q A := by
  have hq : 0 < q := by linarith
  have hD : 0 ≤ gridSquareFunctionSup p q A := gridSquareFunctionSup_nonneg A hp hq
  have hC : 0 ≤ gridWeakColumnSup q A := gridWeakColumnSup_nonneg A q hn
  have hterm (i : Fin m) (j : Fin n) : |(A i j)^2|^(q/2) = |A i j|^q := by
    rw [abs_pow,←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have hE : gridSquareFunctionSup p q A ^ 2 = gridWeakColumnSup q A ^ 2 := by
    rw [squareFunction_operator_eq A hp hq,
      theoremB_small_input_operator hn (fun i j => (A i j)^2) (by positivity : 0 < p/2) (by linarith) (by linarith : 1 ≤ q/2)]
    apply le_antisymm
    · unfold gridWeakColumnSup
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨j,rfl⟩
      have h := pow_le_pow_left₀ (show 0 ≤ (∑ i, |A i j|^q)^(1/q) by positivity)
        (gridWeakColumnSup_test A q j) 2
      rw [←Real.rpow_two,←Real.rpow_mul (by positivity),show 1/q*2=1/(q/2) by ring] at h
      simp_rw [hterm]
      exact h
    · unfold gridWeakColumnSup
      -- monotonicity of the square is proved via a bound on every column
      let M := sSup (Set.range fun j : Fin n => (∑ i, |(A i j)^2|^(q/2))^(1/(q/2)))
      have hM : 0 ≤ M := gridWeakColumnSup_nonneg (fun i j => (A i j)^2) (q/2) hn
      have hmax : sSup (Set.range fun j : Fin n => (∑ i, |A i j|^q)^(1/q)) ≤ Real.sqrt M := by
        letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨j,rfl⟩
        have H := gridWeakColumnSup_test (fun i j => (A i j)^2) (q/2) j
        simp_rw [hterm] at H
        have HH := Real.sqrt_le_sqrt H
        rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity),
          show 1/(q/2)*(1/2)=1/q by ring] at HH
        exact HH
      change (sSup (Set.range fun j : Fin n => (∑ i, |A i j|^q)^(1/q)))^2 ≤ M
      exact (pow_le_pow_left₀ hC hmax 2).trans_eq (Real.sq_sqrt hM)
  have H := congrArg Real.sqrt hE
  rwa [Real.sqrt_sq hD,Real.sqrt_sq hC] at H

/-- Conjugate exponents in the crossing regime yield the row identity D₂. -/
theorem theoremB_crossing_D2 {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q) :
    gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j) =
      gridWeakColumnSup (p/(p-1)) (fun j i => A i j) := by
  have hq : 1 < q := by linarith
  apply theoremB_crossing_D1 hm _ (by positivity)
    ((div_le_iff₀ (by linarith : 0 < q-1)).mpr (by linarith))
    ((le_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith))

/-- Exact transformation of the weak exponent in the p>2 region under
transpose and conjugate exponents. -/
theorem theoremB_dual_weak_exponent {p : ℝ} (hp : 2 < p) :
    2*(p/(p-1))/(2-p/(p-1)) = 2*p/(p-2) := by
  have h1 : p-1 ≠ 0 := by linarith
  have h2 : p-2 ≠ 0 := by linarith
  have he : 2-p/(p-1) = (p-2)/(p-1) := by field_simp; ring
  rw [he]
  field_simp
  <;> ring

theorem theoremB_double_conjugate {p : ℝ} (hp : 1 < p) :
    (p/(p-1))/(p/(p-1)-1) = p := by
  have h1 : p-1 ≠ 0 := by linarith
  have he : p/(p-1)-1 = 1/(p-1) := by field_simp; ring
  rw [he]
  field_simp

/-- Transfer any quantitative finite Gaussian upper estimate for the
conjugate exponents below two to the original p,q above two. -/
theorem theoremB_upper_above_two {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q C : ℝ} (hp : 2 < p) (hpq : p ≤ q)
    (hdual : (∫ z, matrixOperator (q/(q-1)) (p/(p-1))
      (gaussianMatrix (fun j i=>A i j) z) ∂stdGaussianE (n*m)) ≤
      C*(gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)+
         gridSquareFunctionSup ((p/(p-1))/(p/(p-1)-1)) ((q/(q-1))/(q/(q-1)-1)) A+
         weakRankValue (fun i => (∑ j, |A i j|^(2*(p/(p-1))/(2-p/(p-1))))^(1/(2*(p/(p-1))/(2-p/(p-1))))))) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      C*(gridSquareFunctionSup p q A+gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)+
         weakRankValue (fun i => (∑ j, |A i j|^(2*p/(p-2)))^(1/(2*p/(p-2))))) := by
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := hp1.trans_le hpq
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  rw [rankedFar_integral_transpose A hpt hqv]
  rw [theoremB_double_conjugate hp1,theoremB_double_conjugate hq1,theoremB_dual_weak_exponent hp] at hdual
  linarith

/-- Complete homogeneous Gaussian upper estimate for the superquadratic
region 2<p≤q<∞, by applying the certified subquadratic theorem under duality. -/
theorem theoremB_superquadratic {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      (rankedGaussianC*(q^(1/2+1/(p/(p-1)))/(1-(p/(p-1))/2)))*
      (gridSquareFunctionSup p q A+gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i=>A i j)+
        rankedColumnNorm (2*p/(p-2)) (fun j i=>A i j)) := by
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := hp1.trans_le hpq
  let t := p/(p-1)
  let v := q/(q-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  have hvt : v ≤ t := by
    dsimp [v,t]
    apply (div_le_div_iff₀ (by linarith : 0 < q-1) (by linarith : 0 < p-1)).mpr
    nlinarith
  have ht : t < 2 := by
    dsimp [t]
    exact (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have H := rankedGaussian_homogeneous (show 0 < n*m by rwa [mul_comm]) (fun j i=>A i j)
    hqv.symm.lt hvt ht
  rw [rankedFar_integral_transpose A hpt hqv]
  dsimp [t,v] at H
  unfold rankedGaussianScale at H
  rw [theoremB_double_conjugate hp1,theoremB_double_conjugate hq1,theoremB_dual_weak_exponent hp] at H
  exact H.trans_eq (by ring)

/-- Fixed-column Gaussian norms, including integrability and the correct
weak-column Lipschitz constant. -/
theorem theoremB_column_gaussian {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (j : Fin n) {q W : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (hW : 0 < W)
    (hweak : (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ W) :
    let F := fun z : GSpace (m*n) => (∑ i, |gaussianMatrix A z i j|^q)^(1/q)
    LipschitzWith ⟨W,hW.le⟩ F ∧ Integrable F (stdGaussianE (m*n)) ∧
    (∫ z, F z ∂stdGaussianE (m*n)) ≤ gaussianMomentFactor q*(∑ i, |A i j|^q)^(1/q) := by
  intro F
  classical
  have hq0 : 0 < q := by linarith
  let x : Fin n → ℝ := fun k => if k=j then 1 else 0
  have hx : (∑ k, |x k|^q) ≤ 1 := by
    have H (k : Fin n) : |x k|^q = if k=j then 1 else 0 := by
      by_cases h : k=j <;> simp [x,h,Real.zero_rpow hq0.ne']
    simp_rw [H]
    simp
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
  obtain ⟨hi,he⟩ := rectangle_gaussian_fixed_mean A Finset.univ x hq
  simp_rw [E] at hi he
  have H : rectangleSquareOutput q A Finset.univ x = (∑ i, |A i j|^q)^(1/q) := by
    simp [rectangleSquareOutput,hrow]
  rw [H] at he
  refine ⟨?_,hi,he⟩
  let B : Fin m → Fin n → ℝ := fun i k=>if k=j then A i k else 0
  have hs : 0 < 2*q/(2-q) := by positivity
  have hB (k : Fin n) : (∑ i, |B i k|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ W := by
    by_cases hk : k=j
    · simpa [B,hk] using hweak
    · simp only [B,hk,if_false,abs_zero,Real.zero_rpow hs.ne',Finset.sum_const_zero,
        Real.zero_rpow (by positivity : (1/(2*q/(2-q))) ≠ 0)]
      exact hW.le
  have henergy (y : rectangleDualBall m q) :
      (∑ i ∈ Finset.univ, ∑ k, (A i k)^2*(x k)^2*(y.val i)^2) ≤ W^2 := by
    by_cases hq1 : q=1
    · have hy : ∀ i, |y.val i| ≤ 1 := by simpa [hq1] using y.property
      have H : (Real.sqrt (∑ i, (A i j)^2)) ≤ W := by
        rw [hq1] at hweak
        norm_num [Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] at hweak ⊢
        exact hweak
      have H' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H 2
      rw [Real.sq_sqrt (by positivity)] at H'
      refine le_trans ?_ H'
      apply Finset.sum_le_sum
      intro i _
      have HE : (∑ k, (A i k)^2*(x k)^2*(y.val i)^2) = (A i j)^2*(y.val i)^2 := by
        simp [x,ite_pow,mul_ite]
      rw [HE]
      apply mul_le_of_le_one_right (sq_nonneg _)
      have H'' := pow_le_pow_left₀ (abs_nonneg _) (hy i) 2
      simpa [sq_abs] using H''
    · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hy : ∑ i, |y.val i|^(q/(q-1)) ≤ 1 := by simpa [hq1] using y.property
      have H := matrix_weak_variance_manuscript B hq' le_rfl hq2 (L := 1/W^2)
        (by positivity) (fun k=>by
          have he : Real.sqrt (1/(1/W^2)) = W := by rw [one_div,one_div,inv_inv,Real.sqrt_sq hW.le]
          rw [he]
          exact hB k) x y.val hx hy
      rw [one_div,one_div,inv_inv] at H
      refine le_trans ?_ H
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k=j <;> simp [B,x,hk]
  have HL := rectangle_gaussian_lipschitz A Finset.univ x hq ⟨W,hW.le⟩ henergy
  simpa only [E] using HL

/-- The p=1 endpoint below two: direct ranked maximum of fixed Gaussian
columns, with no reduction to a divergent limit as p approaches one. -/
theorem theoremB_pone_below_two {m n : ℕ} (hd : 0 < m*n) (A : Fin m → Fin n → ℝ)
    {q K : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) (hK : 0 < K)
    (hweak : rankedColumnNorm (2*q/(2-q)) A ≤ K) :
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor q*gridWeakColumnSup q A+3*K := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let b := fun j => (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q)))
  let e := gridSort b
  let L (j : Fin n) : ℝ≥0 := ⟨K/Real.sqrt (rankLog j.val),by positivity⟩
  let f : Fin n → GSpace (m*n) → ℝ := fun j z=> (∑ i, |gaussianMatrix A z i (e j)|^q)^(1/q)
  have hlog (j : Fin n) : 0 < rankLog j.val := by linarith [rank_lower j.val]
  have hL (j : Fin n) : 0 < L j := by
    change 0 < K/Real.sqrt (rankLog j.val)
    exact div_pos hK (Real.sqrt_pos.mpr (hlog j))
  have hbj (j : Fin n) : b (e j) ≤ (L j:ℝ) := by
    have H := (weakRank_rearrangement b (fun j=>by dsimp [b]; positivity)).2 j
    have HH := H.trans hweak
    change b (e j)*Real.sqrt (rankLog j.val) ≤ K at HH
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (hlog j))).mpr HH
  have HL (j : Fin n) := theoremB_column_gaussian A (e j) hq hq2
    (show 0 < (L j:ℝ) from hL j) (hbj j)
  obtain ⟨hi,he⟩ := ranked_uncentered_maximum hd f L hL (fun j=>(HL j).1)
    hK (fun j=>by
      change (K/Real.sqrt (rankLog j.val))^2*rankLog j.val ≤ K^2
      rw [div_pow,Real.sq_sqrt (hlog j).le]
      rw [div_mul_cancel₀ _ (hlog j).ne'])
    (fun j=>(HL j).2.2.trans (mul_le_mul_of_nonneg_left (gridWeakColumnSup_test A q (e j))
      (gaussianMomentFactor_nonneg q))) (fun j z=>by dsimp [f]; positivity)
  let F := Finset.univ.sup' Finset.univ_nonempty f
  have hdom (z : GSpace (m*n)) : matrixOperator 1 q (gaussianMatrix A z) ≤ F z := by
    rw [theoremB_small_input_operator hn _ (by norm_num) (by norm_num) hq]
    unfold gridWeakColumnSup F
    rw [Finset.sup'_apply]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have H := Finset.le_sup' (fun k=> f k z) (Finset.mem_univ (e.symm j))
    simpa [f] using H
  exact (integral_mono (gaussianMatrix_operator_integrable A (by norm_num) hq) hi hdom).trans he

/-- Direct homogeneous endpoint, valid also for the zero matrix. -/
theorem theoremB_pone_below_two_homogeneous {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) :
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gaussianMomentFactor q*gridWeakColumnSup q A+3*rankedColumnNorm (2*q/(2-q)) A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h0 : 0 ≤ rankedColumnNorm (2*q/(2-q)) A := weakRankValue_nonneg _
  have h := theoremB_pone_below_two hd A hq hq2
    (K := rankedColumnNorm (2*q/(2-q)) A+ε/3) (by positivity) (by linarith)
  linarith

/-- The other crossing identity in the manuscript: p≤q≤2. -/
theorem theoremB_crossing_D1_small_q {m n : ℕ} (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq2 : q ≤ 2) :
    gridSquareFunctionSup p q A = gridWeakColumnSup q A := by
  have hq := hp.trans_le hpq
  let C := gridWeakColumnSup q A
  have hC : 0 ≤ C := gridWeakColumnSup_nonneg A q hn
  apply le_antisymm
  · unfold gridSquareFunctionSup
    letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have hball : ∑ j, |x.val j|^q ≤ 1 :=
      (Finset.sum_le_sum fun j _=> Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
        (matrixTest_abs_le_one hp x j) hp.le hpq).trans x.property
    have hrow (i : Fin m) : (rowSquare A x.val i)^q ≤ ∑ j, |A i j|^q * |x.val j|^q := by
      unfold rowSquare
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
      have H := sum_rpow_subadditive Finset.univ (fun j=> (A i j*x.val j)^2)
        (fun j=>sq_nonneg _) (show 0 < q/2 by positivity) (show q/2 ≤ 1 by linarith)
      rw [show (1:ℝ)/2*q=q/2 by ring]
      have he (j : Fin n) : ((A i j*x.val j)^2)^(q/2) = |A i j|^q * |x.val j|^q := by
        rw [←sq_abs (A i j*x.val j),←Real.rpow_two,←Real.rpow_mul (abs_nonneg _),show (2:ℝ)*(q/2)=q by ring,
          abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      simp_rw [he] at H
      exact H
    have hc (j : Fin n) : (∑ i, |A i j|^q) ≤ C^q := by
      have H := Real.rpow_le_rpow (by positivity) (gridWeakColumnSup_test A q j) hq.le
      rwa [←Real.rpow_mul (by positivity),one_div_mul_cancel hq.ne',Real.rpow_one] at H
    have H : (∑ i, (rowSquare A x.val i)^q) ≤ C^q := by
      calc
        _ ≤ ∑ i, ∑ j, |A i j|^q * |x.val j|^q := Finset.sum_le_sum (fun i _=>hrow i)
        _ = ∑ j, (∑ i, |A i j|^q)*|x.val j|^q := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
        _ ≤ ∑ j, C^q*|x.val j|^q := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hc j) (by positivity)
        _ ≤ C^q := by rw [←Finset.mul_sum]; exact mul_le_of_le_one_right (Real.rpow_nonneg hC _) hball
    have HH := Real.rpow_le_rpow (Finset.sum_nonneg fun i _=>Real.rpow_nonneg (Real.sqrt_nonneg _) _) H
      (by positivity : 0 ≤ 1/q)
    rwa [←Real.rpow_mul hC,mul_one_div_cancel hq.ne',Real.rpow_one] at HH
  · unfold gridWeakColumnSup
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨j,rfl⟩
    have H := Real.rpow_le_rpow (by positivity) (gridSquareFunctionSup_column_power A hp hq j) (by positivity : 0 ≤ 1/q)
    rwa [←Real.rpow_mul (gridSquareFunctionSup_nonneg A hp hq),mul_one_div_cancel hq.ne',Real.rpow_one] at H

/-- Exact D₁ and weak rank term suffice at p=1 below two. -/
theorem theoremB_pone_subquadratic {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 1 ≤ q) (hq2 : q < 2) :
    (∫ z, matrixOperator 1 q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      gridSquareFunctionSup 1 q A+3*rankedColumnNorm (2*q/(2-q)) A := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
  refine (theoremB_pone_below_two_homogeneous hd A hq hq2).trans ?_
  rw [theoremB_crossing_D1_small_q hn A (by norm_num) hq hq2.le]
  exact add_le_add (mul_le_of_le_one_left (gridWeakColumnSup_nonneg A q hn)
    (gaussianMomentFactor_le_one (by linarith) hq2.le)) le_rfl

#print axioms theoremB_small_input_operator
#print axioms theoremB_crossing_D1
#print axioms theoremB_crossing_D2
#print axioms theoremB_dual_weak_exponent
#print axioms theoremB_double_conjugate
#print axioms theoremB_upper_above_two
#print axioms theoremB_superquadratic
#print axioms theoremB_column_gaussian
#print axioms theoremB_pone_below_two
#print axioms theoremB_pone_below_two_homogeneous
#print axioms theoremB_crossing_D1_small_q
#print axioms theoremB_pone_subquadratic
end
end APSS

import APSS_GaussianUniformReduction
import Mathlib.Data.Real.Pointwise

open MeasureTheory GaussianMeasure Set
open scoped BigOperators Pointwise
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The finite square-function norm from (sf1); its transposed version at the
conjugate exponents is (sf2). -/
def gridSquareFunctionSup {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p => (∑ i, (rowSquare A x.val i)^q)^(1/q))

theorem gridSquareFunctionSup_bdd {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    BddAbove (Set.range fun x : MatrixTestBall n p => (∑ i, (rowSquare A x.val i)^q)^(1/q)) := by
  refine ⟨(∑ i, (Real.sqrt (∑ j, (A i j)^2))^q)^(1/q),?_⟩
  rintro _ ⟨x,rfl⟩
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ hq.le
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply sq_le_sq.mpr
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (matrixTest_abs_le_one hp x j)

theorem gridSquareFunctionSup_nonneg {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 ≤ gridSquareFunctionSup p q A := by
  exact (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _).trans
    (le_csSup (gridSquareFunctionSup_bdd A hp hq) (Set.mem_range_self (matrixTestZero n p hp)))

theorem gridSquareFunctionSup_test_power {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : Fin n → ℝ) (hx : ∑ j, |x j|^p ≤ 1) :
    (∑ i, (rowSquare A x i)^q) ≤ (gridSquareFunctionSup p q A)^q := by
  have H : (∑ i, (rowSquare A x i)^q)^(1/q) ≤ gridSquareFunctionSup p q A :=
    le_csSup (gridSquareFunctionSup_bdd A hp hq) (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)
  have Hs : 0 ≤ (∑ i, (rowSquare A x i)^q) := Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg Hs _) H hq.le
  rw [← Real.rpow_mul Hs,one_div_mul_cancel hq.ne',Real.rpow_one] at H'
  exact H'

theorem gridSquareFunctionSup_column_power {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (j : Fin n) :
    (∑ i, |A i j|^q) ≤ (gridSquareFunctionSup p q A)^q := by
  classical
  let x : Fin n → ℝ := fun k => if k = j then 1 else 0
  have hx : (∑ k, |x k|^p) ≤ 1 := by
    have Hx (k : Fin n) : |x k|^p = if k = j then 1 else 0 := by
      by_cases h : k = j <;> simp [x,h,Real.zero_rpow hp.ne']
    simp_rw [Hx]
    simp
  have H (i : Fin m) : rowSquare A x i = |A i j| := by
    unfold rowSquare x
    simp [mul_ite,ite_pow,Real.sqrt_sq_eq_abs]
  simpa only [H] using gridSquareFunctionSup_test_power A hp hq x hx

theorem gridUniform_rowSquare_scale {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : Fin m) :
    rowSquare (fun i j => c*A i j) x i = c*rowSquare A x i := by
  unfold rowSquare
  have H : (∑ j, (c*A i j*x j)^2) = c^2*(∑ j, (A i j*x j)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc]

theorem gridSquareFunctionSup_scale {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q c : ℝ} (hq : 0 < q) (hc : 0 ≤ c) :
    gridSquareFunctionSup p q (fun i j => c*A i j) = c*gridSquareFunctionSup p q A := by
  unfold gridSquareFunctionSup
  have H (x : MatrixTestBall n p) :
      (∑ i, (rowSquare (fun i j => c*A i j) x.val i)^q)^(1/q) =
        c*(∑ i, (rowSquare A x.val i)^q)^(1/q) := by
    simp_rw [gridUniform_rowSquare_scale A x.val hc]
    have Hpow (i : Fin m) : (c*rowSquare A x.val i)^q = c^q*(rowSquare A x.val i)^q :=
      Real.mul_rpow hc (Real.sqrt_nonneg _)
    simp_rw [Hpow,←Finset.mul_sum]
    have Hs : 0 ≤ (∑ i, (rowSquare A x.val i)^q) := Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) Hs,←Real.rpow_mul hc,mul_one_div_cancel hq.ne',Real.rpow_one]
  simp_rw [H]
  have hset : (Set.range fun x : MatrixTestBall n p =>
      c*(∑ i, (rowSquare A x.val i)^q)^(1/q)) =
      c • (Set.range fun x : MatrixTestBall n p => (∑ i, (rowSquare A x.val i)^q)^(1/q)) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  rw [hset,Real.sSup_smul_of_nonneg hc]
  rfl

/-- Maximum weak column norm used in the uniform Gaussian estimate. -/
def gridWeakColumnSup {m n : ℕ} (s : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun j => (∑ i, |A i j|^s)^(1/s))

theorem gridWeakColumnSup_bdd {m n : ℕ} (A : Fin m → Fin n → ℝ) (s : ℝ) :
    BddAbove (Set.range fun j => (∑ i, |A i j|^s)^(1/s)) :=
  (Set.finite_range _).bddAbove

theorem gridWeakColumnSup_test {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (s : ℝ) (j : Fin n) :
    (∑ i, |A i j|^s)^(1/s) ≤ gridWeakColumnSup s A :=
  le_csSup (gridWeakColumnSup_bdd A s) (Set.mem_range_self j)

theorem gridWeakColumnSup_nonneg {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (s : ℝ) (hn : 0 < n) : 0 ≤ gridWeakColumnSup s A :=
  (Real.rpow_nonneg (by positivity) _).trans (gridWeakColumnSup_test A s ⟨0,hn⟩)

theorem gridWeakColumnSup_scale {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) :
    gridWeakColumnSup s (fun i j => c*A i j) = c*gridWeakColumnSup s A := by
  unfold gridWeakColumnSup
  have H (j : Fin n) :
      (∑ i, |c*A i j|^s)^(1/s) = c*(∑ i, |A i j|^s)^(1/s) := by
    simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _),←Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity),←Real.rpow_mul hc,mul_one_div_cancel hs.ne',Real.rpow_one]
  simp_rw [H]
  have hset : (Set.range fun j : Fin n => c*(∑ i, |A i j|^s)^(1/s)) =
      c • (Set.range fun j : Fin n => (∑ i, |A i j|^s)^(1/s)) := by
    ext r
    simp only [Set.mem_range, Set.mem_smul_set]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  rw [hset,Real.sSup_smul_of_nonneg hc]
  rfl

/-- Exact positive homogeneity of the concrete finite matrix operator norm. -/
theorem gridUniform_matrixOperator_scale {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q c : ℝ} (hp : 0 < p) (hq : 0 < q) (hc : 0 ≤ c) :
    matrixOperator p q (fun i j => c*A i j) = c*matrixOperator p q A := by
  unfold matrixOperator matrixPowerSup
  have H (x : MatrixTestBall n p) :
      (∑ i, matrixRowPower q (fun j => c*A i j) x.val) =
        c^q*(∑ i, matrixRowPower q (A i) x.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold matrixRowPower
    have he : (∑ j, c*A i j*x.val j) = c*(∑ j, A i j*x.val j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he,abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [H]
  have hset : (Set.range fun x : MatrixTestBall n p =>
      c^q*(∑ i, matrixRowPower q (A i) x.val)) =
      c^q • (Set.range fun x : MatrixTestBall n p => ∑ i, matrixRowPower q (A i) x.val) := by
    ext r
    simp only [Set.mem_range,Set.mem_smul_set]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  rw [hset,Real.sSup_smul_of_nonneg (Real.rpow_nonneg hc _)]
  change _ = _
  rw [show c^q • sSup (Set.range fun x : MatrixTestBall n p => ∑ i, matrixRowPower q (A i) x.val) =
      c^q*matrixPowerSup p q A from rfl]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (matrixPowerSup_nonneg hp hq A),←Real.rpow_mul hc,mul_one_div_cancel hq.ne',Real.rpow_one]
  rfl

/-- The deterministic quantity normalized to one in the proof of the uniform bound. -/
def gridUniformScale {m n : ℕ} (p q L : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup p q A + gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j) +
    gridWeakColumnSup (2*q/(2-q)) A * Real.sqrt L

/-- Precisely the five deterministic conditions of the normalized reduction. -/
def gridUniformNormalized {m n : ℕ} (p q L : ℝ) (A : Fin m → Fin n → ℝ) : Prop :=
  (∀ i, ∑ j, |A i j|^(p/(p-1)) ≤ 1) ∧
  (∀ j, ∑ i, |A i j|^q ≤ 1) ∧
  (∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L)) ∧
  (∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1) ∧
  (∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1)

theorem gridUniform_normalization {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (hn : 0 < n) {p q L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 0 < L) (hA : A ≠ 0) :
    let S := gridUniformScale p q L A
    0 < S ∧ gridUniformNormalized p q L (fun i j => S⁻¹*A i j) := by
  intro S
  let t := p/(p-1)
  let v := q/(q-1)
  let s := 2*q/(2-q)
  let D1 := gridSquareFunctionSup p q A
  let D2 := gridSquareFunctionSup v t (fun j i => A i j)
  let w := gridWeakColumnSup s A
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hd1 : 0 ≤ D1 := gridSquareFunctionSup_nonneg A hp0 hq0
  have hd2 : 0 ≤ D2 := gridSquareFunctionSup_nonneg _ hv ht
  have hw : 0 ≤ w := gridWeakColumnSup_nonneg A s hn
  have hD1pos : 0 < D1 := by
    by_contra! hh
    have hz : D1 = 0 := le_antisymm hh hd1
    apply hA
    funext i j
    have H := gridSquareFunctionSup_column_power A hp0 hq0 j
    change _ ≤ D1^q at H
    rw [hz,Real.zero_rpow hq0.ne'] at H
    have H' := (Finset.single_le_sum (f := fun k => |A k j|^q) (fun k _ => by positivity)
      (Finset.mem_univ i)).trans H
    change A i j = 0
    by_contra hne
    exact (not_lt_of_ge H') (Real.rpow_pos_of_pos (abs_pos.mpr hne) q)
  have hSdef : S = D1+D2+w*Real.sqrt L := rfl
  have hS : 0 < S := by rw [hSdef]; positivity
  let B := fun i j => S⁻¹*A i j
  have hc : 0 ≤ S⁻¹ := by positivity
  have h1 : gridSquareFunctionSup p q B ≤ 1 := by
    rw [gridSquareFunctionSup_scale A hq0 hc]
    change S⁻¹*D1 ≤ 1
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hS).2
    rw [one_mul,hSdef]
    linarith [mul_nonneg hw (Real.sqrt_nonneg L)]
  have h2 : gridSquareFunctionSup v t (fun j i => B i j) ≤ 1 := by
    rw [gridSquareFunctionSup_scale (fun j i => A i j) ht hc]
    change S⁻¹*D2 ≤ 1
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hS).2
    rw [one_mul,hSdef]
    linarith [mul_nonneg hw (Real.sqrt_nonneg L)]
  have h3 : gridWeakColumnSup s B ≤ Real.sqrt (1/L) := by
    rw [gridWeakColumnSup_scale A hs hc]
    change S⁻¹*w ≤ Real.sqrt (1/L)
    rw [←div_eq_inv_mul,Real.sqrt_div (by norm_num : 0 ≤ (1:ℝ)),Real.sqrt_one]
    apply (div_le_div_iff₀ hS (Real.sqrt_pos.mpr hL)).2
    rw [one_mul,hSdef]
    linarith
  have h1q : (gridSquareFunctionSup p q B)^q ≤ 1 := by
    simpa using Real.rpow_le_rpow (gridSquareFunctionSup_nonneg B hp0 hq0) h1 hq0.le
  have h2t : (gridSquareFunctionSup v t (fun j i => B i j))^t ≤ 1 := by
    simpa using Real.rpow_le_rpow (gridSquareFunctionSup_nonneg (fun j i => B i j) hv ht) h2 ht.le
  exact ⟨hS,
    fun i => (gridSquareFunctionSup_column_power (fun j i => B i j) hv ht i).trans h2t,
    fun j => (gridSquareFunctionSup_column_power B hp0 hq0 j).trans h1q,
    fun j => (gridWeakColumnSup_test B s j).trans h3,
    fun x hx => (gridSquareFunctionSup_test_power B hp0 hq0 x hx).trans h1q,
    fun y hy => (gridSquareFunctionSup_test_power (fun j i => B i j) hv ht y hy).trans h2t⟩

/-- Homogeneous conclusion (including the zero matrix), given a normalized estimate.
The premise is solely the normalized Gaussian bound; no probabilistic or
deterministic estimates about arbitrary matrices are otherwise assumed. -/
theorem gaussian_uniform_homogeneous_reduction {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (hn : 0 < n) {p q L C : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 0 < L)
    (hbound : ∀ B : Fin m → Fin n → ℝ, gridUniformNormalized p q L B →
      Integrable (fun w => matrixOperator p q (gaussianMatrix B w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix B w) ∂stdGaussianE (m*n)) ≤ C) :
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        C*gridUniformScale p q L A := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < q := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  by_cases hA : A = 0
  · subst A
    have H : (fun w => matrixOperator p q (gaussianMatrix (0 : Fin m → Fin n → ℝ) w)) =
        fun _ => (0:ℝ) := by
      funext w
      rw [show gaussianMatrix (0 : Fin m → Fin n → ℝ) w = 0 by
        funext i j; simp [gaussianMatrix]]
      exact matrixOperator_zero hp0 hqv
    have he : gridUniformScale p q L (0 : Fin m → Fin n → ℝ) = 0 := by
      let O : Fin m → Fin n → ℝ := 0
      have hs : 0 < 2*q/(2-q) := by positivity
      have ht : 0 < p/(p-1) := by positivity
      have h1 := gridSquareFunctionSup_scale O hq0 (p := p) (c := 0) le_rfl
      have h2 := gridSquareFunctionSup_scale (fun j i => O i j) (p := q/(q-1)) ht (c := 0) le_rfl
      have h3 := gridWeakColumnSup_scale O hs (c := 0) le_rfl
      unfold gridUniformScale
      have hO : (fun i j => 0*O i j) = O := by funext i j; simp [O]
      have hOt : (fun j i => 0*O i j) = (fun j i => O i j) := by funext j i; simp [O]
      rw [hO,zero_mul] at h1 h3
      rw [hOt,zero_mul] at h2
      change gridSquareFunctionSup p q O + gridSquareFunctionSup (q/(q-1)) (p/(p-1))
        (fun j i => O i j) + gridWeakColumnSup (2*q/(2-q)) O * Real.sqrt L = 0
      rw [h1,h2,h3,zero_mul,add_zero,add_zero]
    rw [H,he,mul_zero]
    simp
  · obtain ⟨hS,hB⟩ := gridUniform_normalization A hn hp hpq hq2 hL hA
    let S := gridUniformScale p q L A
    let B := fun i j => S⁻¹*A i j
    obtain ⟨hi,he⟩ := hbound B hB
    have H : (fun w => matrixOperator p q (gaussianMatrix A w)) =
        fun w => S*matrixOperator p q (gaussianMatrix B w) := by
      funext w
      rw [←gridUniform_matrixOperator_scale (gaussianMatrix B w) hp0 hq0 hS.le]
      congr 1
      funext i j
      unfold gaussianMatrix B
      rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ hS.ne',one_mul]
    rw [H]
    refine ⟨hi.const_mul S,?_⟩
    rw [integral_const_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he hS.le

#print axioms gridSquareFunctionSup_bdd
#print axioms gridSquareFunctionSup_nonneg
#print axioms gridSquareFunctionSup_test_power
#print axioms gridSquareFunctionSup_column_power
#print axioms gridUniform_rowSquare_scale
#print axioms gridSquareFunctionSup_scale
#print axioms gridWeakColumnSup_bdd
#print axioms gridWeakColumnSup_test
#print axioms gridWeakColumnSup_nonneg
#print axioms gridWeakColumnSup_scale
#print axioms gridUniform_matrixOperator_scale
#print axioms gridUniform_normalization
#print axioms gaussian_uniform_homogeneous_reduction
end
end APSS

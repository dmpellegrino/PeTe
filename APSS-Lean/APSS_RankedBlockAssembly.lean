import APSS_RankedWeakColumns
import APSS_GridUniformComplete
import APSS_RectangularRounding

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Duality of the actual finite matrix operator norm. -/
theorem rankedBlock_operator_dual {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {p q v t : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v) :
    matrixOperator p q M = matrixOperator v t (fun j i => M i j) := by
  have E (x : Fin n → ℝ) (y : Fin m → ℝ) :
      massBilinear M x y = massBilinear (fun j i => M i j) y x := by
    unfold massBilinear
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply le_antisymm
  · apply matrixOperator_le_of_massBilinear M hpt.left_pos hqv
      (matrixOperator_nonneg hqv.symm.left_pos hpt.symm.left_pos _)
    intro x y hx hy
    rw [E]
    exact massBilinear_le_operator _ hqv.symm.left_pos hpt.symm y x hy hx
  · apply matrixOperator_le_of_massBilinear (fun j i => M i j) hqv.symm.left_pos hpt.symm
      (matrixOperator_nonneg hpt.left_pos hqv.left_pos _)
    intro y x hy hx
    rw [← E]
    exact massBilinear_le_operator _ hpt.left_pos hqv x y hx hy

/-- Column-block decomposition with disjoint columns and bounded row overlap.
This is the deterministic estimate in (near), with exact overlap factor. -/
theorem rankedBlock_near_operator {m n N : ℕ} (M : Fin m → Fin n → ℝ)
    (level : Fin n → Fin N) (I : Fin N → Finset (Fin m))
    (hsupp : ∀ i j, i ∉ I (level j) → M i j = 0)
    {p q v t H K : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hvt : v ≤ t) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hover : ∀ i, (∑ k : Fin N, if i ∈ I k then (1:ℝ) else 0) ≤ H)
    (hblock : ∀ k, matrixOperator p q (fun i j => if level j = k then M i j else 0) ≤ K) :
    matrixOperator p q M ≤ K*H^(1/t) := by
  classical
  let B : Fin N → Fin n → Fin m → ℝ := fun k j i => if level j = k then M i j else 0
  have ht := hpt.symm.left_pos
  have hv := hqv.symm.left_pos
  rw [rankedBlock_operator_dual M hpt hqv]
  apply rectangle_operator_le_output_bound _ hv ht (mul_nonneg hK (Real.rpow_nonneg hH _))
  intro y hy
  let y' := fun k i => if i ∈ I k then y i else 0
  let F := fun k => ∑ j, |∑ i, B k j i * y' k i|^t
  have he (k : Fin N) (j : Fin n) :
      (∑ i, B k j i*y' k i) = if level j = k then ∑ i, M i j*y i else 0 := by
    by_cases hk : level j = k
    · rw [if_pos hk]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈I k
      · simp [B,y',hk,hi]
      · have hz := hsupp i j (by simpa [hk] using hi)
        simp [B,y',hk,hi,hz]
    · simp [B,y',hk]
  have hsum : (∑ j, |∑ i, M i j*y i|^t) = ∑ k, F k := by
    dsimp [F]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    symm
    rw [Finset.sum_eq_single (level j)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb,Real.zero_rpow ht.ne']
    · simp
  have hres (k : Fin N) : (∑ i, |y' k i|^v) ≤ 1 := by
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_)) hy
    by_cases hi : i∈I k
    · simp [y',hi]
    · simp [y',hi,Real.zero_rpow hv.ne',Real.rpow_nonneg (abs_nonneg _) _]
  have hb (k : Fin N) : matrixOperator v t (B k) ≤ K := by
    rw [← rankedBlock_operator_dual (fun i j => if level j = k then M i j else 0) hpt hqv]
    exact hblock k
  have hF (k : Fin N) : F k ≤ K^t * (∑ i, |y' k i|^v) := by
    have Hk := matrixOperator_global hv ht (B k) (y' k)
    refine Hk.trans ?_
    apply mul_le_mul (Real.rpow_le_rpow (matrixOperator_nonneg hv ht _) (hb k) ht.le) _ (by positivity)
      (Real.rpow_nonneg hK _)
    exact Real.rpow_le_self_of_le_one (by positivity) (hres k) ((le_div_iff₀ hv).mpr (by linarith))
  have hmass : (∑ k, ∑ i, |y' k i|^v) ≤ H := by
    rw [Finset.sum_comm]
    have E (i : Fin m) : (∑ k, |y' k i|^v) = |y i|^v*(∑ k : Fin N, if i∈I k then (1:ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hi : i∈I k <;> simp [y',hi,Real.zero_rpow hv.ne']
    simp_rw [E]
    calc
      _ ≤ ∑ i, |y i|^v*H := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hover i) (by positivity)
      _ = (∑ i, |y i|^v)*H := by rw [Finset.sum_mul]
      _ ≤ H := by simpa using mul_le_mul_of_nonneg_right hy hH
  have Hsum : ∑ k, F k ≤ K^t*H := by
    calc
      _ ≤ ∑ k, K^t*(∑ i, |y' k i|^v) := Finset.sum_le_sum (fun k _ => hF k)
      _ = K^t*(∑ k, ∑ i, |y' k i|^v) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hK _)
  rw [hsum]
  have hFsum0 : 0 ≤ ∑ k : Fin N, F k := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have H' := Real.rpow_le_rpow hFsum0 Hsum (one_div_nonneg.mpr ht.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) hH,←Real.rpow_mul hK,mul_one_div_cancel ht.ne',Real.rpow_one] at H'
  exact H'


/-- The dyadic Lipschitz constants are compatible with the Gaussian rank
maximal inequality, uniformly in the number of levels. -/
theorem rankedBlock_dyadic_rankLog (k : ℕ) :
    rankLog k ≤ (2:ℝ)^k := by
  have H := Real.log_le_sub_one_of_pos (show (0:ℝ)<(k:ℝ)+2 by positivity)
  unfold rankLog
  linarith [weakDyadic_ge_rank k]

theorem rankedBlock_dyadic_maximum {d N : ℕ} [Nonempty (Fin N)] (hd : 0 < d)
    (f : Fin N → GSpace d → ℝ) (L : Fin N → ℝ≥0) {K γ : ℝ}
    (hK : 0 < K) (hL : ∀ j, 0 < L j)
    (hf : ∀ j, LipschitzWith (L j) (f j))
    (hdecay : ∀ j, (L j:ℝ)^2 ≤ K^2/(2:ℝ)^j.val)
    (hmean : ∀ j, (∫ z, f j z ∂stdGaussianE d) ≤ γ)
    (hpos : ∀ j z, 0 ≤ f j z) :
    let F := Finset.univ.sup' Finset.univ_nonempty f
    Integrable F (stdGaussianE d) ∧ (∫ z, F z ∂stdGaussianE d) ≤ γ+3*K := by
  apply ranked_uncentered_maximum hd f L hL hf hK _ hmean hpos
  intro j
  have H := rankedBlock_dyadic_rankLog j.val
  have Hp : 0 < (2:ℝ)^j.val := by positivity
  calc
    _ ≤ (K^2/(2:ℝ)^j.val)*(2:ℝ)^j.val := by
      exact mul_le_mul (hdecay j) H (by linarith [rank_lower j.val]) (by positivity)
    _ = _ := by field_simp

/-- Expected near-block estimate for arbitrary coefficient matrix and column levels,
derived from the local uniform mean and Lipschitz bounds. -/
theorem rankedBlock_near_integral {m n N : ℕ} [Nonempty (Fin N)] (hd : 0 < m*n)
    (C : Fin m → Fin n → ℝ) (level : Fin n → Fin N) (I : Fin N → Finset (Fin m))
    (hsupp : ∀ i j, i ∉ I (level j) → C i j = 0)
    {p q v t H K γ : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hvt : v ≤ t) (hH : 0 ≤ H) (hK : 0 < K)
    (hover : ∀ i, (∑ k : Fin N, if i ∈ I k then (1:ℝ) else 0) ≤ H)
    (L : Fin N → ℝ≥0) (hL : ∀ j, 0 < L j)
    (hf : ∀ j, LipschitzWith (L j) (fun z : GSpace (m*n) =>
      matrixOperator p q (gaussianMatrix (fun i k => if level k=j then C i k else 0) z)))
    (hdecay : ∀ j, (L j:ℝ)^2 ≤ K^2/(2:ℝ)^j.val)
    (hmean : ∀ j, (∫ z, matrixOperator p q
        (gaussianMatrix (fun i k => if level k=j then C i k else 0) z) ∂stdGaussianE (m*n)) ≤ γ) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix C z)) (stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤ H^(1/t)*(γ+3*K) := by
  classical
  let f := fun j (z : GSpace (m*n)) => matrixOperator p q
      (gaussianMatrix (fun i k => if level k=j then C i k else 0) z)
  have hpos (j) (z) : 0 ≤ f j z := matrixOperator_nonneg hpt.left_pos hqv.left_pos _
  obtain ⟨hi,he⟩ := rankedBlock_dyadic_maximum hd f L hK hL hf hdecay hmean hpos
  let F := Finset.univ.sup' Finset.univ_nonempty f
  change Integrable F (stdGaussianE (m*n)) at hi
  change (∫ z, F z ∂stdGaussianE (m*n)) ≤ γ+3*K at he
  have hF (z) (j : Fin N) : f j z ≤ F z := by
    dsimp [F]; rw [Finset.sup'_apply]
    exact Finset.le_sup' (fun j => f j z) (Finset.mem_univ j)
  have Hdom (z) : matrixOperator p q (gaussianMatrix C z) ≤ F z*H^(1/t) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty (Fin N))
    have hs : ∀ i k, i ∉ I (level k) → gaussianMatrix C z i k = 0 := by
      intro i k hi
      simp [gaussianMatrix,hsupp i k hi]
    apply rankedBlock_near_operator _ level I hs hpt hqv hvt hH ((hpos j z).trans (hF z j)) hover
    intro j
    have E : (fun i k => if level k=j then gaussianMatrix C z i k else 0) =
        gaussianMatrix (fun i k => if level k=j then C i k else 0) z := by
      funext i k
      by_cases hk : level k=j <;> simp [gaussianMatrix,hk]
    rw [E]
    exact hF z j
  have hiA := gaussianMatrix_operator_integrable C hpt.left_pos hqv.lt.le
  refine ⟨hiA,(integral_mono hiA (hi.mul_const _) Hdom).trans ?_⟩
  rw [integral_mul_const]
  calc
    _ ≤ (γ+3*K)*H^(1/t) := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hH _)
    _ = _ := mul_comm _ _


/-- Entrywise partition into the three exact parts used in Theorem B. -/
def rankedBlock_nearPart {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (level : Fin n → ℕ) (t : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => if (2:ℝ)^(level j)/(16*t) ≤ r i ∧ r i < 16*(2:ℝ)^(level j) then A i j else 0
def rankedBlock_lowerPart {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (level : Fin n → ℕ) (t : ℝ) : Fin m → Fin n → ℝ :=
  fun i j => if r i < (2:ℝ)^(level j)/(16*t) then A i j else 0
def rankedBlock_upperPart {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (level : Fin n → ℕ) : Fin m → Fin n → ℝ :=
  fun i j => if 16*(2:ℝ)^(level j) ≤ r i then A i j else 0

theorem rankedBlock_partition {m n : ℕ} (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ)
    (level : Fin n → ℕ) {t : ℝ} (ht : 1 ≤ t) :
    A = rankedBlock_nearPart A r level t + rankedBlock_lowerPart A r level t +
      rankedBlock_upperPart A r level := by
  funext i j
  have H : (2:ℝ)^(level j)/(16*t) ≤ 16*(2:ℝ)^(level j) := by
    apply (div_le_iff₀ (by positivity : 0 < 16*t)).mpr
    nlinarith [show 0 ≤ (2:ℝ)^(level j) by positivity]
  by_cases h₁ : r i < (2:ℝ)^(level j)/(16*t)
  · simp [rankedBlock_nearPart,rankedBlock_lowerPart,rankedBlock_upperPart,h₁,
      not_le_of_gt (h₁.trans_le H),not_le_of_gt h₁]
  · by_cases h₂ : r i < 16*(2:ℝ)^(level j)
    · simp [rankedBlock_nearPart,rankedBlock_lowerPart,rankedBlock_upperPart,h₁,h₂,le_of_not_gt h₁,not_le_of_gt h₂]
    · simp [rankedBlock_nearPart,rankedBlock_lowerPart,rankedBlock_upperPart,h₁,h₂,le_of_not_gt h₂]

/-- Integrate the triangle inequality over the common Gaussian space. -/
theorem rankedBlock_integral_three {m n : ℕ} (A T U W : Fin m → Fin n → ℝ)
    (hA : A = T+U+W) {p q v CT CU CW : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hT : (∫ z, matrixOperator p q (gaussianMatrix T z) ∂stdGaussianE (m*n)) ≤ CT)
    (hU : (∫ z, matrixOperator p q (gaussianMatrix U z) ∂stdGaussianE (m*n)) ≤ CU)
    (hW : (∫ z, matrixOperator p q (gaussianMatrix W z) ∂stdGaussianE (m*n)) ≤ CW) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ CT+CU+CW := by
  have hq : 1 ≤ q := hqv.lt.le
  have hiA := gaussianMatrix_operator_integrable A hp hq
  have hiT := gaussianMatrix_operator_integrable T hp hq
  have hiU := gaussianMatrix_operator_integrable U hp hq
  have hiW := gaussianMatrix_operator_integrable W hp hq
  have Hdom (z : GSpace (m*n)) : matrixOperator p q (gaussianMatrix A z) ≤
      matrixOperator p q (gaussianMatrix T z)+matrixOperator p q (gaussianMatrix U z)+
        matrixOperator p q (gaussianMatrix W z) := by
    rw [hA,gaussianMatrix_add,gaussianMatrix_add]
    exact (matrixOperator_add_le _ _ hp hqv).trans (add_le_add (matrixOperator_add_le _ _ hp hqv) le_rfl)
  refine ⟨hiA,(integral_mono hiA ((hiT.add hiU).add hiW) Hdom).trans ?_⟩
  change (∫ z, ((fun z => matrixOperator p q (gaussianMatrix T z)) +
      fun z => matrixOperator p q (gaussianMatrix U z)) z +
      matrixOperator p q (gaussianMatrix W z) ∂stdGaussianE (m*n)) ≤ CT+CU+CW
  rw [integral_add (hiT.add hiU) hiW]
  change (∫ z, matrixOperator p q (gaussianMatrix T z) +
      matrixOperator p q (gaussianMatrix U z) ∂stdGaussianE (m*n)) +
      (∫ z, matrixOperator p q (gaussianMatrix W z) ∂stdGaussianE (m*n)) ≤ CT+CU+CW
  rw [integral_add hiT hiU]
  linarith
#print axioms rankedBlock_operator_dual
#print axioms rankedBlock_near_operator
#print axioms rankedBlock_dyadic_rankLog
#print axioms rankedBlock_dyadic_maximum
#print axioms rankedBlock_near_integral
#print axioms rankedBlock_partition
#print axioms rankedBlock_integral_three
end
end APSS

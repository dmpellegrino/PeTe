import APSS_TheoremBInfinityOutput
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 700000

/-- Actual operator norm from the cube to a finite ℓq output. -/
def matrixFromInfinity {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixCube n => (∑ i, |∑ j,A i j*x.val j|^q)^(1/q))

/-- Exact deterministic duality for a cube input and finite q>1. -/
theorem matrixFromInfinity_dual {m n : ℕ} (A : Fin m → Fin n → ℝ) {q : ℝ} (hq : 1 < q) :
    matrixFromInfinity q A = matrixOperator (q/(q-1)) 1 (fun j i=>A i j) := by
  let t := q/(q-1)
  have hqt : q.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  let C := matrixOperator t 1 (fun j i=>A i j)
  have hC : 0 ≤ C := matrixOperator_nonneg hqt.right_pos (by norm_num) _
  letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
  have hSum (x : Fin n → ℝ) (y : Fin m → ℝ) :
      (∑ i, (∑ j,A i j*x j)*y i) = ∑ j, (∑ i,A i j*y i)*x j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have H (x : MatrixCube n) : (∑ i, |∑ j,A i j*x.val j|^q)^(1/q) ≤ C := by
    obtain ⟨y,hy⟩ := rectangleDualBall_attains hq.le (fun i=>∑ j,A i j*x.val j)
    have hy' : ∑ i, |y.val i|^t ≤ 1 := by
      simpa [ne_of_gt hq,t] using y.property
    have HT := matrixOperator_global hqt.right_pos (q:=1) (by norm_num) (fun j i=>A i j) y.val
    simp only [Real.rpow_one] at HT
    have hpow : (∑ i, |y.val i|^t)^(1/t) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hy' (by positivity : 0 ≤ 1/t)
    change (∑ j, |∑ i,A i j*y.val i|) ≤ C*(∑ i, |y.val i|^t)^(1/t) at HT
    rw [←hy,hSum]
    calc
      _ ≤ ∑ j, |∑ i,A i j*y.val i| := Finset.sum_le_sum fun j _=>by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (x.property j)
      _ ≤ C := HT.trans (mul_le_of_le_one_right hC hpow)
  have hB : BddAbove (Set.range fun x : MatrixCube n => (∑ i, |∑ j,A i j*x.val j|^q)^(1/q)) :=
    ⟨C,by rintro _ ⟨x,rfl⟩; exact H x⟩
  change matrixFromInfinity q A = C
  apply le_antisymm
  · unfold matrixFromInfinity
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact H x)
  · have hC' : 0 ≤ matrixFromInfinity q A := by
      unfold matrixFromInfinity
      apply Real.sSup_nonneg
      rintro _ ⟨x,rfl⟩
      positivity
    apply rectangle_operator_le_output_bound _ hqt.right_pos (by norm_num) hC'
    intro y hy
    let x : MatrixCube n := ⟨fun j=>gridSign (∑ i,A i j*y i),fun j=>le_of_eq (gridSign_abs _)⟩
    let Y : rectangleDualBall m q := ⟨y,by simpa [ne_of_gt hq,t] using hy⟩
    have H' := rectangleDualBall_le hq.le (fun i=>∑ j,A i j*x.val j) Y
    have E : (∑ j, |∑ i,A i j*y i|) = ∑ j,(∑ i,A i j*y i)*x.val j := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [x]
      by_cases h : 0 ≤ ∑ i,A i j*y i
      · simp [gridSign,h,abs_of_nonneg h]
      · simp [gridSign,h,abs_of_nonpos (le_of_lt (lt_of_not_ge h))]
    have hT : (∑ i, |∑ j,A i j*x.val j|^q)^(1/q) ≤ matrixFromInfinity q A := by
      unfold matrixFromInfinity
      exact le_csSup hB (Set.mem_range_self x)
    simp only [Real.rpow_one,one_div,inv_one]
    rw [E,←hSum]
    exact (le_abs_self _).trans (H'.trans hT)

/-- Exchange expectation under Gaussian matrix transposition for any operator
functional whose deterministic transpose partner is integrable. -/
theorem theoremB_gaussian_transpose_function {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (F : (Fin m → Fin n → ℝ) → ℝ) (G : (Fin n → Fin m → ℝ) → ℝ)
    (hFG : ∀ M, F M = G (fun j i=>M i j))
    (hi : Integrable (fun z=>G (gaussianMatrix (fun j i=>A i j) z)) (stdGaussianE (n*m))) :
    (∫ z, F (gaussianMatrix A z) ∂stdGaussianE (m*n)) =
      ∫ z, G (gaussianMatrix (fun j i=>A i j) z) ∂stdGaussianE (n*m) := by
  let h : Fin (n*m) ≃ Fin (m*n) := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)
  let R : GSpace (m*n) → GSpace (n*m) := fun z =>
      (EuclideanSpace.equiv (Fin (n*m)) ℝ).symm (fun j => z (h j))
  have hR : Measurable R := by dsimp [R]; fun_prop
  have hlaw : (stdGaussianE (m*n)).map R = stdGaussianE (n*m) := rankedFar_gaussian_coord_perm h
  rw [← hlaw,integral_map hR.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with z
    rw [hFG]
    congr 1
    funext j i
    change A i j*z (finProdFinEquiv (i,j)) = A i j*z (h (finProdFinEquiv (j,i)))
    have E : h (finProdFinEquiv (j,i)) = finProdFinEquiv (i,j) := by
      dsimp only [h,Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [E]
  · rw [hlaw]
    exact hi.aestronglyMeasurable

/-- Infinity-input scale: the first square function uses the all-ones cube
test and the second is the transposed finite-power square function. -/
def theoremBInfinityInputScale {m n : ℕ} (q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  matrixDualOne q (fun j i=>A i j)+matrixDOne (q/(q-1)) 1 (fun j i=>A i j)

theorem theoremB_infinityInput {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (A : Fin m → Fin n → ℝ),
      gaussianMomentFactor 1*theoremBInfinityInputScale q A ≤
        2*(∫ z, matrixFromInfinity q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, matrixFromInfinity q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*theoremBInfinityInputScale q A := by
  let t := q/(q-1)
  have hqt : q.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨C,hC,H⟩ := theoremB_qone_two_sided hqt.symm.lt
  refine ⟨C,hC,?_⟩
  intro m n _ _ A
  let B := fun j i=>A i j
  have HE := theoremB_gaussian_transpose_function A (matrixFromInfinity q) (matrixOperator t 1)
    (fun M=>matrixFromInfinity_dual M hq) (gaussianMatrix_operator_integrable B hqt.right_pos le_rfl)
  rw [HE]
  have H' := H n m B
  unfold theoremBInfinityInputScale
  dsimp [B,t] at H' ⊢
  rw [theoremB_double_conjugate hq,add_comm] at H'
  exact H'

/-- The ℓ1→ℓ∞ norm is precisely the maximal absolute matrix entry. -/
theorem matrixOneToInfinity_eq {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    matrixToInfinity 1 A = theoremBEntryMax A := by
  classical
  let C := theoremBEntryMax A
  have hC : 0 ≤ C := absMaxOn_nonneg _ _
  letI : Nonempty (MatrixTestBall n 1) := ⟨matrixTestZero n 1 (by norm_num)⟩
  have H (x : MatrixTestBall n 1) : absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j) ≤ C := by
    apply absMaxOn_le _ _ hC
    intro i _
    have hx : ∑ j, |x.val j| ≤ 1 := by simpa using x.property
    calc
      _ ≤ ∑ j, |A i j*x.val j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j,C*|x.val j| := Finset.sum_le_sum fun j _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_le_absMaxOn Finset.univ
           (fun ij : Fin m×Fin n=>A ij.1 ij.2) (Finset.mem_univ (i,j))) (abs_nonneg _)
      _ ≤ C := by rw [←Finset.mul_sum]; exact mul_le_of_le_one_right hC hx
  have hB : BddAbove (Set.range fun x : MatrixTestBall n 1 => absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j)) :=
    ⟨C,by rintro _ ⟨x,rfl⟩; exact H x⟩
  change matrixToInfinity 1 A = C
  apply le_antisymm
  · unfold matrixToInfinity
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact H x)
  · have hM : 0 ≤ matrixToInfinity 1 A := by
      unfold matrixToInfinity
      apply Real.sSup_nonneg
      rintro _ ⟨x,rfl⟩
      exact absMaxOn_nonneg _ _
    apply absMaxOn_le _ _ hM
    intro ij _
    let x : MatrixTestBall n 1 := ⟨fun j=>if j=ij.2 then 1 else 0,by simp [apply_ite]⟩
    have HT : absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j) ≤ matrixToInfinity 1 A := le_csSup hB (Set.mem_range_self x)
    have he : (∑ j,A ij.1 j*x.val j)=A ij.1 ij.2 := by simp [x,mul_ite]
    have HA := abs_le_absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j) (Finset.mem_univ ij.1)
    rw [he] at HA
    exact HA.trans HT

theorem theoremB_oneToInfinity (m n : ℕ) (A : Fin m → Fin n → ℝ) :
    (∫ z, matrixToInfinity 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) = theoremBEntryMean A := by
  simp_rw [matrixOneToInfinity_eq,theoremBEntryMean]

#print axioms matrixFromInfinity_dual
#print axioms theoremB_gaussian_transpose_function
#print axioms theoremB_infinityInput
#print axioms matrixOneToInfinity_eq
#print axioms theoremB_oneToInfinity
end
end APSS

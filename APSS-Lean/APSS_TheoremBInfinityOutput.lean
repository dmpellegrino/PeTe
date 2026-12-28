import APSS_TheoremBPOneExact
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 700000

/-- Operator norm into ℓ∞, through the actual power-ball tests. -/
def matrixToInfinity {m n : ℕ} (p : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p =>
    absMaxOn Finset.univ (fun i=>∑ j, A i j*x.val j))

/-- Finite input-to-infinity is exactly the maximum ℓp' row norm. -/
theorem matrixToInfinity_dual {m n : ℕ} (hm : 0 < m) (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 1 < p) :
    matrixToInfinity p A = matrixOperator 1 (p/(p-1)) (fun j i=>A i j) := by
  let t := p/(p-1)
  let C := gridWeakColumnSup t (fun j i=>A i j)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  rw [theoremB_small_input_operator hm _ (by norm_num) (by norm_num) hpt.symm.lt.le]
  change matrixToInfinity p A = C
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hpt.left_pos⟩
  have hC := gridWeakColumnSup_nonneg (fun j i=>A i j) t hm
  have H (x : MatrixTestBall n p) : absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j) ≤ C := by
    apply absMaxOn_le _ _ hC
    intro i _
    have hpower : (∑ j, |x.val j|^p)^(1/p) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) x.property (by positivity : 0 ≤ 1/p)
    have HH := Real.inner_le_Lp_mul_Lq Finset.univ (fun j=>|A i j|) (fun j=>|x.val j|) hpt.symm
    simp only [abs_abs] at HH
    have htest : (∑ j, |A i j|^t)^(1/t) ≤ C := gridWeakColumnSup_test (fun j i=>A i j) t i
    change |∑ j,A i j*x.val j| ≤ C
    calc
      _ ≤ ∑ j, |A i j*x.val j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |A i j| * |x.val j| := by simp_rw [abs_mul]
      _ ≤ _ := HH
      _ ≤ (∑ j, |A i j|^t)^(1/t) := mul_le_of_le_one_right (by positivity) hpower
      _ ≤ _ := htest
  apply le_antisymm
  · unfold matrixToInfinity
    exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact H x)
  · have hB : BddAbove (Set.range fun x : MatrixTestBall n p => absMaxOn Finset.univ (fun i=>∑ j,A i j*x.val j)) :=
      ⟨C,by rintro _ ⟨x,rfl⟩; exact H x⟩
    letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    unfold C gridWeakColumnSup
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    obtain ⟨x,hx,he⟩ := finite_power_dual_attains (fun j=>A i j) hpt.symm
    change (∑ j, |A i j|^t)^(1/t) ≤ matrixToInfinity p A
    rw [←he]
    let X : MatrixTestBall n p := ⟨x,hx⟩
    have HT : absMaxOn Finset.univ (fun i=>∑ j,A i j*X.val j) ≤ matrixToInfinity p A := by
      unfold matrixToInfinity
      exact le_csSup hB (Set.mem_range_self X)
    have HA : |∑ j,A i j*x j| ≤ absMaxOn Finset.univ (fun i=>∑ j,A i j*x j) :=
      abs_le_absMaxOn Finset.univ (fun i=>∑ j,A i j*x j) (Finset.mem_univ i)
    exact (le_abs_self _).trans (HA.trans HT)

/-- Gaussian transposition for a finite input and infinite output. -/
theorem matrixToInfinity_gaussian_dual {m n : ℕ} (hm : 0 < m)
    (A : Fin m → Fin n → ℝ) {p : ℝ} (hp : 1 < p) :
    (∫ z, matrixToInfinity p (gaussianMatrix A z) ∂stdGaussianE (m*n)) =
    ∫ z, matrixOperator 1 (p/(p-1)) (gaussianMatrix (fun j i=>A i j) z) ∂stdGaussianE (n*m) := by
  let h : Fin (n*m) ≃ Fin (m*n) := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)
  let F : GSpace (m*n) → GSpace (n*m) := fun z =>
      (EuclideanSpace.equiv (Fin (n*m)) ℝ).symm (fun j => z (h j))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hlaw : (stdGaussianE (m*n)).map F = stdGaussianE (n*m) := rankedFar_gaussian_coord_perm h
  rw [← hlaw,integral_map hF.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with z
    rw [matrixToInfinity_dual hm _ hp]
    congr 1
    funext j i
    change A i j*z (finProdFinEquiv (i,j)) = A i j*z (h (finProdFinEquiv (j,i)))
    have E : h (finProdFinEquiv (j,i)) = finProdFinEquiv (i,j) := by
      dsimp only [h, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [E]
  · rw [hlaw]
    have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
    exact (gaussianMatrix_operator_integrable _ (by norm_num) hpt.symm.lt.le).aestronglyMeasurable

/-- The exact B scale for q=∞ uses the conjugate transposed p=1 scale. -/
def theoremBInfinityOutputScale {m n : ℕ} (p : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  if 2 < p then theoremBPOneLowScale (p/(p-1)) (fun j i=>A i j)
  else theoremBPOneCrossScale (p/(p-1)) (fun j i=>A i j)

/-- Two-sided B in the finite input, infinite output regime. -/
theorem theoremB_infinityOutput {p : ℝ} (hp : 1 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m n : ℕ} (hd : 0 < m*n) (A : Fin m → Fin n → ℝ),
      c*theoremBInfinityOutputScale p A ≤
        (∫ z, matrixToInfinity p (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, matrixToInfinity p (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*theoremBInfinityOutputScale p A := by
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  by_cases h2 : 2<p
  · refine ⟨theoremBLowerConstant/2,3,by positivity [theoremBLowerConstant_pos],by norm_num,?_⟩
    intro m n hd A
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
    rw [theoremBInfinityOutputScale,if_pos h2,matrixToInfinity_gaussian_dual hm A hp]
    have ht : p/(p-1)<2 := (div_lt_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    exact theoremB_pone_subquadratic_exact (by rwa [mul_comm]) _ hpt.symm.lt.le ht
  · refine ⟨min (gaussianMomentFactor 1) 1/3,max (gaussianMomentFactor (p/(p-1))) (3/gaussianMaxLowerConstant),
      div_pos (lt_min gaussianMomentFactor_one_pos (by norm_num)) (by norm_num),
      (gaussianMomentFactor_nonneg _).trans (le_max_left _ _),?_⟩
    intro m n hd A
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h=>by simp [h] at hd)
    rw [theoremBInfinityOutputScale,if_neg h2,matrixToInfinity_gaussian_dual hm A hp]
    have ht : 2≤p/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    exact theoremB_pone_crossing_exact (by rwa [mul_comm]) _ ht

#print axioms matrixToInfinity_dual
#print axioms matrixToInfinity_gaussian_dual
#print axioms theoremB_infinityOutput
end
end APSS

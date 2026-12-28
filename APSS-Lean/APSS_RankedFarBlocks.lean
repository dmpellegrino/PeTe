import APSS_RankedBlockAssembly
import APSS_RectangularGaussianEnvelope

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Permuting the Gaussian coordinates (also between equal-cardinality Fin types)
preserves their joint law. -/
theorem rankedFar_gaussian_coord_perm {d e : ℕ} (h : Fin e ≃ Fin d) :
    (stdGaussianE d).map (fun z : GSpace d =>
      (EuclideanSpace.equiv (Fin e) ℝ).symm (fun j => z (h j))) = stdGaussianE e := by
  have hi := (stdGaussianE_coord_independent d).precomp h.injective
  have hm : ∀ j : Fin e, Measurable (fun z : GSpace d => z (h j)) := fun j => by fun_prop
  have H := (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hm j).aemeasurable)).mp hi
  simp_rw [stdGaussianE_coord_law] at H
  rw [show stdGaussianE e =
    (Measure.pi fun _ : Fin e => gaussianReal 0 1).map
      (EuclideanSpace.equiv (Fin e) ℝ).symm from rfl, ← H, Measure.map_map]
  · rfl
  · fun_prop
  · fun_prop

/-- Gaussian transposition respects expected operator norm duality. -/
theorem rankedFar_integral_transpose {m n : ℕ} (C : Fin m → Fin n → ℝ)
    {p q v t : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v) :
    (∫ z, matrixOperator p q (gaussianMatrix C z) ∂stdGaussianE (m*n)) =
    (∫ z, matrixOperator v t (gaussianMatrix (fun j i => C i j) z) ∂stdGaussianE (n*m)) := by
  let h : Fin (n*m) ≃ Fin (m*n) := finProdFinEquiv.symm.trans
    ((Equiv.prodComm (Fin n) (Fin m)).trans finProdFinEquiv)
  let F : GSpace (m*n) → GSpace (n*m) := fun z =>
      (EuclideanSpace.equiv (Fin (n*m)) ℝ).symm (fun j => z (h j))
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hlaw : (stdGaussianE (m*n)).map F = stdGaussianE (n*m) :=
    rankedFar_gaussian_coord_perm h
  rw [← hlaw,integral_map hF.aemeasurable]
  · apply integral_congr_ae
    filter_upwards with z
    rw [rankedBlock_operator_dual _ hpt hqv]
    congr 1
    funext j i
    change C i j*z (finProdFinEquiv (i,j)) = C i j*z (h (finProdFinEquiv (j,i)))
    have E : h (finProdFinEquiv (j,i)) = finProdFinEquiv (i,j) := by
      dsimp only [h, Equiv.trans_apply]
      rw [Equiv.symm_apply_apply]
      rfl
    rw [E]
  · rw [hlaw]
    exact (gaussianMatrix_operator_integrable _ hqv.symm.left_pos hpt.symm.lt.le).aestronglyMeasurable

/-- Zeroing any set of entries decreases the square-function norm. -/
theorem rankedFar_square_mono {m n : ℕ} (A C : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hC : ∀ i j, |C i j| ≤ |A i j|) :
    gridSquareFunctionSup p q C ≤ gridSquareFunctionSup p q A := by
  unfold gridSquareFunctionSup
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  apply le_trans _ (le_csSup (gridSquareFunctionSup_bdd A hp hq) (Set.mem_range_self x))
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Real.rpow_le_rpow (Real.sqrt_nonneg _) _ hq.le
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  apply sq_le_sq.mpr
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hC i j) (abs_nonneg _)

/-- The dyadic reciprocal sums needed for the two far families. -/
theorem rankedFar_exp_sum_const : 1/(Real.exp 1-1) ≤ 2 := by
  have H := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
  apply (div_le_iff₀ (show 0 < Real.exp 1-1 by linarith)).mpr
  linarith

theorem rankedFar_upper_sum (M : ℕ) :
    (∑ k ∈ Finset.range M, (Real.exp (2*(2:ℝ)^k))⁻¹) ≤ 2 := by
  simp_rw [← Real.exp_neg]
  exact (weakDyadic_W_sum M).trans rankedFar_exp_sum_const

theorem rankedFar_lower_sum (M : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ k ∈ (Finset.range M).filter (fun k => 1 < u*(2:ℝ)^k),
        (Real.exp (u*(2:ℝ)^k))⁻¹) ≤ 2 := by
  rw [Finset.sum_filter]
  simp_rw [← Real.exp_neg]
  exact (weakDyadic_far_sum M u hu).trans rankedFar_exp_sum_const

/-- Upper blocks: disjoint dyadic row bands, with cumulative column sets. -/
theorem rankedFar_upper_bound {m n M : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (col : Fin n → ℕ)
    (row : Fin m → ℕ) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : ∀ i, 16 ≤ r i → row i < M ∧ 16*(2:ℝ)^(row i) ≤ r i ∧ r i < 32*(2:ℝ)^(row i))
    (hcard : ∀ k < M, ((Finset.univ.filter (fun j : Fin n => col j ≤ k)).card:ℝ) ≤ Real.exp (2*(2:ℝ)^k))
    (henergy : ∀ k < M, ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∀ y : rectangleDualBall m q,
      (∑ i ∈ Finset.univ.filter (fun i => 16 ≤ r i ∧ row i = k),
        ∑ j, (rankedBlock_upperPart A r col i j)^2*(x j)^2*(y.val i)^2) ≤
          (2/(Real.exp (2*(2:ℝ)^k))^2)^2) :
    (∫ z, matrixOperator p q (gaussianMatrix (rankedBlock_upperPart A r col) z) ∂stdGaussianE (m*n)) ≤
      2*gaussianMomentFactor q*gridSquareFunctionSup p q A+72 := by
  classical
  let I := fun k : ℕ => Finset.univ.filter (fun i : Fin m => 16 ≤ r i ∧ row i=k)
  let J := fun k : ℕ => Finset.univ.filter (fun j : Fin n => col j≤k)
  let C := rankedBlock_upperPart A r col
  have hI : Set.PairwiseDisjoint (↑(Finset.range M)) I := by
    intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro i hi hil
    simp [I] at hi hil
    exact hkl (hi.2.symm.trans hil.2)
  have hC : ∀ i j, (∀ k ∈ Finset.range M, i∉I k) → C i j=0 := by
    intro i j h
    have hi : ¬ 16 ≤ r i := by
      intro hi
      exact h (row i) (Finset.mem_range.mpr (hr i hi).1) (by simp [I,hi])
    have H : 16 ≤ 16*(2:ℝ)^(col j) := by linarith [weakDyadic_ge_rank (col j)]
    simp [C,rankedBlock_upperPart,show ¬16*(2:ℝ)^(col j)≤r i from fun h' => hi (H.trans h')]
  have hsupp : ∀ k ∈ Finset.range M, ∀ i ∈ I k, ∀ j ∉ J k, C i j=0 := by
    intro k hk i hi j hj
    simp [I] at hi
    simp [J] at hj
    have hpow : (2:ℝ)^(k+1) ≤ 2^(col j) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at hpow
    have HH := (hr i hi.1).2.2
    rw [hi.2] at HH
    have H : r i < 16*(2:ℝ)^(col j) := by linarith
    simp [C,rankedBlock_upperPart,not_le_of_gt H]
  have H := (gaussian_rectangular_bound hd (Finset.range M) I J hI C hC hsupp hp hq
    (fun k => Real.exp (2*(2:ℝ)^k)) (fun _ _ => Real.one_le_exp (by positivity))
    (fun k hk => hcard k (Finset.mem_range.mp hk)) (rankedFar_upper_sum M)
    (fun k hk => henergy k (Finset.mem_range.mp hk))).2
  refine H.trans (add_le_add (mul_le_mul_of_nonneg_left (rankedFar_square_mono A C (by linarith) (by linarith) ?_)
    (by positivity [gaussianMomentFactor_nonneg q])) le_rfl)
  intro i j
  by_cases hh : 16*(2:ℝ)^(col j)≤r i <;> simp [C,rankedBlock_upperPart,hh]

/-- Lower blocks after transposition: disjoint dyadic column bands of the
original matrix and small initial row sets. -/
theorem rankedFar_lower_bound {m n M : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) (r : Fin m → ℝ) (col : Fin n → ℕ)
    {p q v t : ℝ} (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v)
    (hr : ∀ i, 1 ≤ r i) (hcol : ∀ j, col j < M)
    (hcard : ∀ k < M, ((Finset.univ.filter (fun i : Fin m => r i < (2:ℝ)^k/(16*t))).card:ℝ) ≤ Real.exp ((2:ℝ)^k/(16*t)))
    (henergy : ∀ k < M, ∀ x : Fin m → ℝ, (∑ i, |x i|^v ≤ 1) → ∀ y : rectangleDualBall n t,
      (∑ j ∈ Finset.univ.filter (fun j => col j=k), ∑ i,
        (rankedBlock_lowerPart A r col t i j)^2*(x i)^2*(y.val j)^2) ≤
        (2/(Real.exp ((2:ℝ)^k/(16*t)))^2)^2) :
    (∫ z, matrixOperator p q (gaussianMatrix (rankedBlock_lowerPart A r col t) z) ∂stdGaussianE (m*n)) ≤
      2*gaussianMomentFactor t*gridSquareFunctionSup v t (fun j i => A i j)+72 := by
  classical
  let u : ℝ := 1/(16*t)
  have hu : 0 < u := by dsimp [u]; positivity [hpt.symm.left_pos]
  have E (k : ℕ) : u*(2:ℝ)^k=(2:ℝ)^k/(16*t) := by dsimp [u]; ring
  let S := (Finset.range M).filter (fun k => 1 < u*(2:ℝ)^k)
  let I := fun k : ℕ => Finset.univ.filter (fun j : Fin n => col j=k)
  let J := fun k : ℕ => Finset.univ.filter (fun i : Fin m => r i<u*(2:ℝ)^k)
  let C := fun j i => rankedBlock_lowerPart A r col t i j
  have hI : Set.PairwiseDisjoint (↑S) I := by
    intro k _ l _ hkl
    apply Finset.disjoint_left.mpr
    intro i hi hil
    simp [I] at hi hil
    exact hkl (hi.symm.trans hil)
  have hC : ∀ j i, (∀ k∈S, j∉I k) → C j i=0 := by
    intro j i h
    by_cases H : r i<(2:ℝ)^(col j)/(16*t)
    · exfalso
      have hh : 1 < u*(2:ℝ)^(col j) := by rw [E]; exact (hr i).trans_lt H
      exact h (col j) (by simp [S,hcol j,hh]) (by simp [I])
    · simp [C,rankedBlock_lowerPart,H]
  have hsupp : ∀ k∈S, ∀ j∈I k, ∀ i∉J k, C j i=0 := by
    intro k hk j hj i hi
    simp [I] at hj
    simp [J,E] at hi
    simp [C,rankedBlock_lowerPart,hj,hi]
  have H := (gaussian_rectangular_bound (show 0 < n*m by rwa [mul_comm])
    S I J hI C hC hsupp hqv.symm.lt.le hpt.symm.lt.le
    (fun k => Real.exp (u*(2:ℝ)^k)) (fun _ _ => Real.one_le_exp (by positivity))
    (fun k hk => by dsimp [J]; rw [E]; exact hcard k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))
    (rankedFar_lower_sum M hu)
    (fun k hk => by dsimp [I,C]; rw [E]; exact henergy k (Finset.mem_range.mp (Finset.mem_filter.mp hk).1))).2
  rw [rankedFar_integral_transpose _ hpt hqv]
  refine H.trans (add_le_add (mul_le_mul_of_nonneg_left (rankedFar_square_mono _ C hqv.symm.left_pos hpt.symm.left_pos ?_)
    (by positivity [gaussianMomentFactor_nonneg t])) le_rfl)
  intro j i
  by_cases hh : r i<(2:ℝ)^(col j)/(16*t) <;> simp [C,rankedBlock_lowerPart,hh]

#print axioms rankedFar_gaussian_coord_perm
#print axioms rankedFar_integral_transpose
#print axioms rankedFar_square_mono
#print axioms rankedFar_exp_sum_const
#print axioms rankedFar_upper_sum
#print axioms rankedFar_lower_sum
#print axioms rankedFar_upper_bound
#print axioms rankedFar_lower_bound
end
end APSS

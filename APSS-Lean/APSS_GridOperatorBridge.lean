import APSS_GridSummation
import APSS_GridBilinear

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- The two coordinate expressions for the bilinear form agree. -/
theorem gridBilinear_eq_massBilinear {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : gridBilinear A x y = massBilinear A x y := by
  unfold gridBilinear massBilinear
  exact Finset.sum_comm

theorem gridRounded_lattice {N : ℕ} (hN : 0 < N) (k : ℤ) :
    gridLattice N ((k:ℝ)/(2*(N:ℝ))) := by
  refine ⟨k,?_⟩
  field_simp

/-- The previous half-grid result applies directly to the integrable envelope
constructed on the coordinate mesh. -/
theorem gridOperator_le_of_lattice {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {p q v C : ℝ} (hp : 1 ≤ p) (hqv : q.HolderConjugate v) (hC : 0 ≤ C)
    (M : Fin m → Fin n → ℝ)
    (h : ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ,
      (∀ j, gridLattice N (x j)) → (∀ i, gridLattice N (y i)) →
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^v ≤ 1) →
      |gridBilinear M x y| ≤ C) :
    matrixOperator p q M ≤ 4*C := by
  apply matrixOperator_le_of_massBilinear M (by linarith) hqv (by positivity)
  intro x y hx hy
  rw [← gridBilinear_eq_massBilinear]
  exact bilinear_lp_grid_bound hm hn hN p v hp hqv.symm.lt.le M C
    (fun k l _ _ hk hl => h _ _ (fun j => gridRounded_lattice hN (k j))
      (fun i => gridRounded_lattice hN (l i)) hk hl) x y hx hy

/-- The Gaussian matrix operator is integrable, independently of the grid bound. -/
theorem gaussianMatrix_operator_integrable {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) := by
  have H (k : Fin (m*n)) : Integrable (fun z : GSpace (m*n) => z k) (stdGaussianE (m*n)) := by
    have H := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
    rw [← stdGaussianE_coord_law (m*n) k] at H
    exact (integrable_map_measure (by fun_prop : AEStronglyMeasurable id _) (by fun_prop)).mp H
  have he (i : Fin m) (j : Fin n) :
      Integrable (fun z => |gaussianMatrix A z i j|^(1:ℝ)) (stdGaussianE (m*n)) := by
    simp only [Real.rpow_one]
    exact ((H (finProdFinEquiv (i,j))).const_mul (A i j)).abs
  have H' := matrixOperator_moment_integrable hp hq (show (0:ℝ) < 1 by norm_num)
    (stdGaussianE (m*n)) (fun i j z => gaussianMatrix A z i j) (fun i j => by
      unfold gaussianMatrix
      fun_prop) he
  simpa only [Real.rpow_one] using H'

/-- A unit-ball power sum remains bounded by one at a larger exponent. -/
theorem gridPowerBall_mono {d : ℕ} (w : Fin d → ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hw : ∑ i, |w i|^p ≤ 1) :
    ∑ i, |w i|^q ≤ 1 := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans hw
  by_cases h : w i = 0
  · simp [h,Real.zero_rpow hp.ne',Real.zero_rpow (hp.trans_le hpq).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr h) (lp_ball_coord_le_one p hp w hw i) hpq

/-- Bounds needed for the normalized small-entry residual: with L≥3/2,
replace the logarithmic parameter by L+4, allowing for the factor 5 in the
number of mesh values. -/
theorem gridResidual_parameters {m n : ℕ} {L : ℝ} (hL : 3/2 ≤ L)
    (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L) :
    1 ≤ L+4 ∧ (5:ℝ)*((max m n:ℕ):ℝ) ≤ Real.exp (L+4) ∧
      1 + Real.log ((max m n:ℕ):ℝ) ≤ L+4 ∧
      (L+4)^2*L^(-2:ℝ) ≤ 16 := by
  have hLpos : 0 < L := by linarith
  have hn : ((max m n:ℕ):ℝ) ≤ Real.exp L := by
    rw [Nat.cast_max]
    exact (max_le_iff.mpr ⟨le_trans (le_add_of_nonneg_right (Nat.cast_nonneg n)) hsize,
      le_trans (le_add_of_nonneg_left (Nat.cast_nonneg m)) hsize⟩)
  have H5 := Real.add_one_le_exp (4:ℝ)
  have h5 : (5:ℝ) ≤ Real.exp 4 := by linarith
  refine ⟨by linarith,?_,?_,?_⟩
  · rw [Real.exp_add]
    calc
      _ ≤ Real.exp 4 * Real.exp L := mul_le_mul h5 hn (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  · by_cases hN : max m n = 0
    · simp [hN]; linarith
    · have hNpos : 0 < ((max m n:ℕ):ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      have H := Real.log_le_log hNpos hn
      rw [Real.log_exp] at H
      linarith
  · rw [Real.rpow_neg hLpos.le,Real.rpow_two,← div_eq_mul_inv,← div_pow]
    have H : (L+4)/L ≤ 4 := (div_le_iff₀ hLpos).mpr (by linarith)
    calc
      _ ≤ (4:ℝ)^2 := pow_le_pow_left₀ (by positivity) H 2
      _ = _ := by norm_num

/-- Lift a pointwise estimate with one integrable random envelope to an
expectation bound for the operator norm. -/
theorem gaussianGrid_operator_integral {m n N : ℕ} (hm : m ≤ N) (hn : n ≤ N) (hN : 0 < N)
    {p q v a b c : ℝ} (hp : 1 ≤ p) (hqv : q.HolderConjugate v)
    (A : Fin m → Fin n → ℝ) (W : GSpace (m*n) → ℝ)
    (hWi : Integrable W (stdGaussianE (m*n))) (hWn : ∀ z, 0 ≤ W z)
    (hWe : (∫ z, W z ∂stdGaussianE (m*n)) ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x : Fin n → ℝ, ∀ y : Fin m → ℝ,
      (∀ j, gridLattice N (x j)) → (∀ i, gridLattice N (y i)) →
      (∑ j, |x j|^p ≤ 1) → (∑ i, |y i|^v ≤ 1) →
      ∀ z, |gridBilinear (gaussianMatrix A z) x y| ≤ a+b*W z) :
    Integrable (fun z => matrixOperator p q (gaussianMatrix A z)) (stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ 4*(a+b*c) := by
  let μ := stdGaussianE (m*n)
  letI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  have hi := gaussianMatrix_operator_integrable A (show 0 < p by linarith) hqv.lt.le
  have hdom : ∀ z, matrixOperator p q (gaussianMatrix A z) ≤ 4*(a+b*W z) := by
    intro z
    exact gridOperator_le_of_lattice hm hn hN hp hqv (add_nonneg ha (mul_nonneg hb (hWn z))) _ (fun x y hx hy hxp hyv => h x y hx hy hxp hyv z)
  have hInt : Integrable (fun z => 4*(a+b*W z)) μ :=
    ((integrable_const _).add (hWi.const_mul b)).const_mul 4
  refine ⟨hi,(integral_mono hi hInt hdom).trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const _) (hWi.const_mul b),integral_const,integral_const_mul]
  simp only [probReal_univ,one_smul]
  gcongr

#print axioms gridBilinear_eq_massBilinear
#print axioms gridRounded_lattice
#print axioms gridOperator_le_of_lattice
#print axioms gaussianMatrix_operator_integrable
#print axioms gridPowerBall_mono
#print axioms gridResidual_parameters
#print axioms gaussianGrid_operator_integral
end
end APSS

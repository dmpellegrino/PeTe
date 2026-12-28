import APSS_GridSummation
import APSS_GridBilinear

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Transposition interchanges the two variables of the bilinear form. -/
theorem gridBilinear_transpose {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    gridBilinear M x y = gridBilinear (fun j i => M i j) y x := by
  unfold gridBilinear
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact finite linear expansion in the first variable. -/
theorem gridBilinear_sum_input {m n : ℕ} {ι : Type*} (M : Fin m → Fin n → ℝ)
    (S : Finset ι) (a : ι → ℝ) (u : ι → Fin n → ℝ) (y : Fin m → ℝ) :
    gridBilinear M (fun j => ∑ k ∈ S, a k*u k j) y =
      ∑ k ∈ S, a k*gridBilinear M (u k) y := by
  unfold gridBilinear
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := S)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := S)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem gridBilinear_sum_output {m n : ℕ} {ι : Type*} (M : Fin m → Fin n → ℝ)
    (S : Finset ι) (a : ι → ℝ) (u : ι → Fin m → ℝ) (x : Fin n → ℝ) :
    gridBilinear M x (fun i => ∑ k ∈ S, a k*u k i) =
      ∑ k ∈ S, a k*gridBilinear M x (u k) := by
  rw [gridBilinear_transpose M,gridBilinear_sum_input]
  apply Finset.sum_congr rfl
  intro k _
  rw [gridBilinear_transpose M]

/-- Truncation past the dimension is the same as truncation at the dimension. -/
theorem gridTruncation_min_dim {d : ℕ} (w : Fin d → ℝ) (R : ℕ) :
    gridTruncation w R = gridTruncation w (min R d) := by
  by_cases h : R ≤ d
  · rw [min_eq_left h]
  · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)),
      gridTruncation_full w (Nat.le_of_lt (Nat.lt_of_not_ge h)), gridTruncation_full w le_rfl]

theorem gridBilinear_trunc_input {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (R : ℕ) :
    gridBilinear M (gridTruncation x R) y =
      ∑ k ∈ Finset.range (min R n), gridDelta x k * gridBilinear M (gridSignedHead x (k+1)) y := by
  rw [gridTruncation_min_dim x R]
  have H : gridTruncation x (min R n) =
      fun j => ∑ k ∈ Finset.range (min R n), gridDelta x k*gridSignedHead x (k+1) j :=
    funext (gridTruncation_sum_heads x (min R n))
  rw [H,gridBilinear_sum_input]

theorem gridBilinear_trunc_output {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (R : ℕ) :
    gridBilinear M x (gridTruncation y R) =
      ∑ l ∈ Finset.range (min R m), gridDelta y l * gridBilinear M x (gridSignedHead y (l+1)) := by
  rw [gridTruncation_min_dim y R]
  have H : gridTruncation y (min R m) =
      fun i => ∑ l ∈ Finset.range (min R m), gridDelta y l*gridSignedHead y (l+1) i :=
    funext (gridTruncation_sum_heads y (min R m))
  rw [H,gridBilinear_sum_output]

/-- Expansion of both variables in their signed coordinate heads. -/
theorem gridBilinear_double_heads {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    gridBilinear M x y =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m,
        gridDelta x k*gridDelta y l*gridBilinear M (gridSignedHead x (k+1)) (gridSignedHead y (l+1)) := by
  calc
    _ = gridBilinear M (gridTruncation x n) y := by rw [gridTruncation_full x le_rfl]
    _ = ∑ k ∈ Finset.range n, gridDelta x k*gridBilinear M (gridSignedHead x (k+1)) y := by
      rw [gridBilinear_trunc_input,min_self]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      have H : gridBilinear M (gridSignedHead x (k+1)) y =
        ∑ l ∈ Finset.range m, gridDelta y l*gridBilinear M (gridSignedHead x (k+1)) (gridSignedHead y (l+1)) := by
        conv_lhs => rw [←gridTruncation_full y (R := m) le_rfl]
        rw [gridBilinear_trunc_output,min_self]
      rw [H,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- Exact triangular split into a head of one variable and a signed head of the other. -/
theorem gridBilinear_head_split {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    gridBilinear M x y =
      (∑ l ∈ Finset.range m, gridDelta y l*gridBilinear M (gridTruncation x (l+1)) (gridSignedHead y (l+1))) +
      (∑ k ∈ Finset.range n, gridDelta x k*gridBilinear M (gridSignedHead x (k+1)) (gridTruncation y k)) := by
  rw [gridBilinear_double_heads,gridRectangle_split]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    rw [gridBilinear_trunc_input,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · apply Finset.sum_congr rfl
    intro k _
    rw [gridBilinear_trunc_output,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem gridBilinear_signedHead_output_le {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (b : ℕ) :
    |gridBilinear M x (gridSignedHead y b)| ≤ gridTopSum b (fun i => ∑ j, M i j*x j) := by
  unfold gridBilinear
  simp_rw [←Finset.sum_mul]
  have H := gridSignedHead_dot_le y (fun i => ∑ j, M i j*x j) b
  simpa only [mul_comm (gridSignedHead y b _)] using H

/-- Deterministic top-sum bound from the two triangular parts. -/
theorem gridBilinear_heads_le {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    |gridBilinear M x y| ≤
      (∑ l ∈ Finset.range m, gridDelta y l*gridTopSum (l+1) (fun i => ∑ j, M i j*gridTruncation x (l+1) j)) +
      (∑ k ∈ Finset.range n, gridDelta x k*gridTopSum (k+1) (fun j => ∑ i, M i j*gridTruncation y k i)) := by
  rw [gridBilinear_head_split]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul,abs_of_nonneg (gridDelta_nonneg y l)]
    exact mul_le_mul_of_nonneg_left (gridBilinear_signedHead_output_le M _ y (l+1)) (gridDelta_nonneg y l)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul,abs_of_nonneg (gridDelta_nonneg x k),gridBilinear_transpose]
    exact mul_le_mul_of_nonneg_left (gridBilinear_signedHead_output_le (fun j i => M i j) _ x (k+1)) (gridDelta_nonneg x k)

/-- The pointwise inequality used in the Gaussian grid lemma. -/
theorem gridGaussianBilinear_heads_le {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (x : Fin n → ℝ) (y : Fin m → ℝ) (z : GSpace d) :
    |gridBilinear (fun i j => A i j*z (e (i,j))) x y| ≤
      (∑ l ∈ Finset.range m, gridDelta y l*gridTopSum (l+1) (gridMatrixVector A e (gridTruncation x (l+1)) z)) +
      (∑ k ∈ Finset.range n, gridDelta x k*gridTopSum (k+1)
        (gridMatrixVector (fun j i => A i j) (fun ji => e (ji.2,ji.1)) (gridTruncation y k) z)) := by
  change _ ≤
    (∑ l ∈ Finset.range m, gridDelta y l*gridTopSum (l+1)
      (fun i => ∑ j, A i j*gridTruncation x (l+1) j*z (e (i,j)))) +
    (∑ k ∈ Finset.range n, gridDelta x k*gridTopSum (k+1)
      (fun j => ∑ i, A i j*gridTruncation y k i*z (e (i,j))))
  simpa only [mul_right_comm (A _ _) (z _) _] using
    gridBilinear_heads_le (fun i j => A i j*z (e (i,j))) x y

#print axioms gridBilinear_transpose
#print axioms gridBilinear_sum_input
#print axioms gridBilinear_sum_output
#print axioms gridTruncation_min_dim
#print axioms gridBilinear_trunc_input
#print axioms gridBilinear_trunc_output
#print axioms gridBilinear_double_heads
#print axioms gridBilinear_head_split
#print axioms gridBilinear_signedHead_output_le
#print axioms gridBilinear_heads_le
#print axioms gridGaussianBilinear_heads_le
end
end APSS

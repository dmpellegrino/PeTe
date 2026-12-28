import APSS_GridHeads

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- A finite Abel summation identity with its endpoint term. -/
theorem gridAbel_prefix (a c : ℕ → ℝ) (R : ℕ) :
    (∑ r ∈ Finset.range R, (a r-a (r+1))*(∑ j ∈ Finset.range (r+1), c j)) =
      ∑ j ∈ Finset.range R, (a j-a R)*c j := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (f := fun j => (a j-a (R+1))*c j),
      Finset.sum_range_succ (f := c)]
    simp_rw [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
    ring

/-- The exact weighted top-sum identity in the grid proof. -/
theorem gridWeightedTop_eq {d : ℕ} (w z : Fin d → ℝ) :
    (∑ r ∈ Finset.range d, gridDelta w r*gridTopSum (r+1) z) =
      ∑ j ∈ Finset.range d, gridMagnitude w j*gridMagnitude z j := by
  simp_rw [gridDelta,gridTopSum_eq_sorted]
  rw [gridAbel_prefix,gridMagnitude_zero_tail w le_rfl]
  simp

/-- The same identity after taking expectations. -/
theorem gridWeightedTop_integral {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ r ∈ Finset.range m, gridDelta y r*(∫ z, gridTopSum (r+1) (gridMatrixVector A e x z) ∂stdGaussianE d)) =
      ∫ z, ∑ j ∈ Finset.range m, gridMagnitude y j*gridMagnitude (gridMatrixVector A e x z) j ∂stdGaussianE d := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun r _ => (gridGaussianTop_integrable (r+1) A e he x).const_mul (gridDelta y r))]
  congr 1
  funext z
  exact gridWeightedTop_eq y (gridMatrixVector A e x z)

/-- Weighted sums of differences of the decreasing rearrangement, including the
exact coefficient differences used in the harmonic estimate. -/
theorem gridDelta_weighted_sum {d : ℕ} (w : Fin d → ℝ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range d, f (r+1)*gridDelta w r) =
      ∑ r ∈ Finset.range d, (f (r+1)-f r)*gridMagnitude w r + f 0*gridMagnitude w 0 := by
  have H (R : ℕ) : (∑ r ∈ Finset.range R, f (r+1)*gridDelta w r) =
      (∑ r ∈ Finset.range R, (f (r+1)-f r)*gridMagnitude w r) +
        f 0*gridMagnitude w 0 - f R*gridMagnitude w R := by
    induction R with
    | zero => simp
    | succ R ih =>
      rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (f := fun r => (f (r+1)-f r)*gridMagnitude w r)]
      unfold gridDelta
      ring
  rw [H,gridMagnitude_zero_tail w le_rfl,mul_zero,sub_zero]

/-- Split a rectangular sum at k=l, with exact bounds for unequal dimensions. -/
theorem gridRectangle_split (F : ℕ → ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m, F k l) =
      (∑ l ∈ Finset.range m, ∑ k ∈ Finset.range (min (l+1) n), F k l) +
      (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (min k m), F k l) := by
  classical
  have h₁ (l : ℕ) : (Finset.range n).filter (fun k => k ≤ l) = Finset.range (min (l+1) n) := by
    ext k
    simp
    omega
  have h₂ (k : ℕ) : (Finset.range m).filter (fun l => l < k) = Finset.range (min k m) := by
    ext l
    simp
    omega
  calc
    _ = ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range m,
      ((if k ≤ l then F k l else 0) + (if l < k then F k l else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      by_cases h : k ≤ l
      · simp [h,not_lt_of_ge h]
      · simp [h,lt_of_not_ge h]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.range n) (t := Finset.range m)]
      simp_rw [← Finset.sum_filter,h₁,h₂]

#print axioms gridAbel_prefix
#print axioms gridWeightedTop_eq
#print axioms gridWeightedTop_integral
#print axioms gridDelta_weighted_sum
#print axioms gridRectangle_split
end
end APSS

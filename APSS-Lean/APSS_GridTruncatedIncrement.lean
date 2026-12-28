import APSS_GridTruncation

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem gridTruncation_abs_eq {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d) :
    |gridTruncation w R i| = max (|w i|-gridMagnitude w R) 0 := by
  rw [gridTruncation,abs_mul,gridSign_abs,one_mul,abs_of_nonneg (le_max_right _ _)]

theorem gridTruncation_abs_ge_delta {d : ℕ} (w : Fin d → ℝ) (r : ℕ) (i : Fin d)
    (hi : i ∈ gridHeadSupport w (r+1)) :
    gridDelta w r ≤ |gridTruncation w (r+1) i| := by
  have hir : ((gridSort w).symm i).val ≤ r := by
    have H := (Finset.mem_filter.mp hi).2
    omega
  have H := gridMagnitude_antitone w hir
  rw [gridMagnitude_at_rank] at H
  rw [gridTruncation_abs_eq,gridDelta]
  exact (sub_le_sub_right H _).trans (le_max_left _ _)

theorem gridTruncation_delta_attained {d : ℕ} (w : Fin d → ℝ) {r : ℕ} (hr : r < d) :
    ∃ i ∈ gridHeadSupport w (r+1), |gridTruncation w (r+1) i| = gridDelta w r := by
  let i := gridSort w ⟨r,hr⟩
  have hi : ((gridSort w).symm i).val = r := by simp [i]
  have hMag : gridMagnitude w r = |w i| := by
    have H := gridMagnitude_at_rank w i
    rwa [hi] at H
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hi]; omega⟩,?_⟩
  rw [gridTruncation_abs_eq,gridDelta,hMag,max_eq_left]
  rw [← hMag]
  exact gridDelta_nonneg w r

/-- For a strictly positive increment, the smallest nonzero magnitude of
the later truncation is exactly that increment. -/
theorem gridTruncation_delta_minimum {d : ℕ} (w : Fin d → ℝ) {r : ℕ} (hr : r < d)
    (hδ : 0 < gridDelta w r) :
    (∀ i, gridTruncation w (r+1) i ≠ 0 → gridDelta w r ≤ |gridTruncation w (r+1) i|) ∧
      ∃ i, gridTruncation w (r+1) i ≠ 0 ∧ |gridTruncation w (r+1) i| = gridDelta w r := by
  constructor
  · intro i hi
    apply gridTruncation_abs_ge_delta
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! H
    exact hi (gridTruncation_of_rank_ge w _ i H)
  · obtain ⟨i,hi,he⟩ := gridTruncation_delta_attained w hr
    exact ⟨i,fun H => by rw [H,abs_zero] at he; linarith,he⟩

/-- A positive threshold preserves the sign of every nonzero coordinate. -/
theorem gridSign_truncation {d : ℕ} (w : Fin d → ℝ) (R : ℕ) (i : Fin d)
    (h : gridTruncation w R i ≠ 0) :
    gridSign (gridTruncation w R i) = gridSign (w i) := by
  have hpos : 0 < max (|w i|-gridMagnitude w R) 0 := by
    have hn := le_max_right (|w i|-gridMagnitude w R) 0
    by_contra! H
    have he : max (|w i|-gridMagnitude w R) 0 = 0 := le_antisymm H hn
    exact h (by simp [gridTruncation,he])
  by_cases hi : 0 ≤ w i
  · have htr : 0 ≤ gridTruncation w R i := by simp [gridTruncation,gridSign,hi]
    rw [gridSign,if_pos htr,gridSign,if_pos hi]
  · have htr : ¬ 0 ≤ gridTruncation w R i := by
      rw [gridTruncation,gridSign,if_neg hi]
      linarith
    rw [gridSign,if_neg htr,gridSign,if_neg hi]

/-- The previous truncation is recovered from the later one by subtracting
its smallest nonzero magnitude (when the increment is positive). -/
theorem gridTruncation_recover {d : ℕ} (w : Fin d → ℝ) (r : ℕ)
    (hδ : 0 < gridDelta w r) (i : Fin d) :
    gridTruncation w r i =
      gridSign (gridTruncation w (r+1) i) *
        max (|gridTruncation w (r+1) i|-gridDelta w r) 0 := by
  by_cases h : ((gridSort w).symm i).val < r+1
  · have hi : i ∈ gridHeadSupport w (r+1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    have hd := gridTruncation_abs_ge_delta w r i hi
    have hn : gridTruncation w (r+1) i ≠ 0 := by
      intro hz
      rw [hz,abs_zero] at hd
      linarith
    have H := gridMagnitude_antitone w h.le
    rw [gridMagnitude_at_rank] at H
    have hmax : max (|w i|-gridMagnitude w (r+1)) 0 =
        |w i|-gridMagnitude w (r+1) := max_eq_left (sub_nonneg.mpr H)
    rw [gridSign_truncation w _ i hn,gridTruncation_abs_eq,hmax,gridDelta]
    unfold gridTruncation
    rw [show |w i|-gridMagnitude w (r+1)-(gridMagnitude w r-gridMagnitude w (r+1)) =
      |w i|-gridMagnitude w r by ring]
  · have h1 := gridTruncation_of_rank_ge w r i (by omega)
    have h2 := gridTruncation_of_rank_ge w (r+1) i (by omega)
    rw [h1,h2,abs_zero,zero_sub,max_eq_right (by linarith),mul_zero]

/-- The probabilistic forward variance estimate for the actual adjacent
thresholds. There are no abstract support or size assumptions remaining. -/
theorem gaussian_grid_truncation_forward {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (w : Fin n → ℝ) (e : Fin m × Fin n → Fin d)
    (he : Function.Injective e) (r : ℕ) {L K : ℝ}
    (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    let V := fun z : GSpace d =>
      gridAverageMax (b := b) (fun i => ∑ j, A i j*gridTruncation w (r+1) j*z (e (i,j))) -
      gridAverageMax (b := b) (fun i => ∑ j, A i j*gridTruncation w r j*z (e (i,j)))
    HasSubgaussianMGF (fun z => V z-∫ u, V u ∂stdGaussianE d)
      ⟨128*(Real.exp 1)^2*L*K^2*((r+1:ℕ):ℝ)*(gridDelta w r)^2,by positivity⟩ (stdGaussianE d) := by
  intro V
  have H := gaussian_grid_forward_increment_subgaussian hb A
    (gridTruncation w r) (gridTruncation w (r+1)) e he hL hsize
      (gridHeadSupport w (r+1)) (gridDelta_nonneg w r)
      (gridTruncation_increment_abs_le w r) (fun j hj => by
        rw [gridTruncation_increment,if_neg]
        intro hh
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)) hcol
  refine subgaussian_parameter_mono H ?_
  apply NNReal.coe_le_coe.mp
  change 128*(Real.exp 1)^2*L*K^2*((gridHeadSupport w (r+1)).card:ℝ)*(gridDelta w r)^2 ≤ _
  rw [gridHeadSupport_card]
  have hmin : ((min (r+1) n:ℕ):ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast Nat.min_le_left (r+1) n
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmin (by positivity)) (sq_nonneg _)

/-- The corresponding transposed increment bound. -/
theorem gaussian_grid_truncation_transpose {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (e : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (r : ℕ) {L K : ℝ}
    (hL : 1 ≤ L) (hsize : (n:ℝ) ≤ Real.exp L)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    let V := fun z : GSpace d =>
      gridAverageMax (b := b) (fun j => ∑ i, A i j*gridTruncation w (r+1) i*z (e (j,i))) -
      gridAverageMax (b := b) (fun j => ∑ i, A i j*gridTruncation w r i*z (e (j,i)))
    HasSubgaussianMGF (fun z => V z-∫ u, V u ∂stdGaussianE d)
      ⟨128*(Real.exp 1)^2*L*(b:ℝ)*K^2*(gridDelta w r)^2,by positivity⟩ (stdGaussianE d) :=
  gaussian_grid_transpose_increment_subgaussian hb A _ _ e he hL hsize
    (gridDelta_nonneg w r) (gridTruncation_increment_abs_le w r) hcol

#print axioms gridTruncation_abs_eq
#print axioms gridTruncation_abs_ge_delta
#print axioms gridTruncation_delta_attained
#print axioms gridTruncation_delta_minimum
#print axioms gridSign_truncation
#print axioms gridTruncation_recover
#print axioms gaussian_grid_truncation_forward
#print axioms gaussian_grid_truncation_transpose
end
end APSS

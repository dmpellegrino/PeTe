import APSS_GridPartitionMGF

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- The average of the block-maximum sums over all assignments to b groups. -/
def gridAverageMax {m b : ℕ} (z : Fin m → ℝ) : ℝ :=
  (Fintype.card (Fin m → Fin b):ℝ)⁻¹ * ∑ π : Fin m → Fin b, blockMaxSum π z

theorem gridAverageMax_mono {m b : ℕ} (x y : Fin m → ℝ)
    (h : ∀ i, |x i| ≤ |y i|) : gridAverageMax (b := b) x ≤ gridAverageMax (b := b) y :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => blockMaxSum_mono π x y h) (by positivity)

/-- The centered increment of the averaged grouping functional has exactly
the variance proxy required for the grid argument. This is the MGF form of
the independent-block increment inequality; no probabilistic hypotheses are
assumed beyond the standard Gaussian measure. -/
theorem gaussian_grid_averaged_increment_subgaussian {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (x y : Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    {L : ℝ} (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L) :
    let δ := rowSquare A (fun j => y j-x j)
    let V := fun w : GSpace d =>
      gridAverageMax (b := b) (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      gridAverageMax (b := b) (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let C := 128*(Real.exp 1)^2*L*min (∑ i, (δ i)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2)
    HasSubgaussianMGF (fun w => V w-∫ u, V u ∂stdGaussianE d) ⟨C,by positivity⟩ (stdGaussianE d) := by
  intro δ V C
  let μ := stdGaussianE d
  let κ := Fin m → Fin b
  let a := (Fintype.card κ:ℝ)⁻¹
  let Vπ := fun (π : κ) (w : GSpace d) =>
    blockMaxSum π (fun i => ∑ j, A i j*y j*w (e (i,j))) -
    blockMaxSum π (fun i => ∑ j, A i j*x j*w (e (i,j)))
  let Uπ := fun (π : κ) w => Vπ π w-∫ u, Vπ π u ∂μ
  letI : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hc : (Fintype.card κ:ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := κ)
  have hnorm : ∑ _π : κ, a = 1 := by simp [a,hc]
  have H (π : κ) : HasSubgaussianMGF (Uπ π) (⟨C,by dsimp [C]; positivity⟩ : ℝ≥0) μ :=
    gaussian_grid_partition_subgaussian A x y e he π hL hsize
  have hi (π : κ) : Integrable (Vπ π) μ := by
    have hh := (H π).integrable.add (integrable_const (∫ u, Vπ π u ∂μ))
    exact hh.congr (Filter.Eventually.of_forall fun w => by dsimp [Uπ]; ring)
  have hV : V = fun w => a*∑ π : κ, Vπ π w := by
    funext w
    dsimp [V,gridAverageMax,a,Vπ,κ]
    rw [Finset.sum_sub_distrib,mul_sub]
  have hG := subgaussian_weighted_average Finset.univ Uπ (fun _ => a)
    (fun _ _ => by positivity) hnorm (fun π _ => H π)
  apply hG.congr
  filter_upwards [] with w
  rw [hV]
  simp only [Uπ,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  change _ = _ - ∫ u, a*(∑ π : κ, Vπ π u) ∂μ
  rw [integral_const_mul,integral_finsetSum _ (fun π _ => hi π)]

/-- The one-sided tail estimate for the averaged grouping functional. -/
theorem gaussian_grid_averaged_increment_tail {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (x y : Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    {L u : ℝ} (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L) (hu : 0 ≤ u) :
    let δ := rowSquare A (fun j => y j-x j)
    let V := fun w : GSpace d =>
      gridAverageMax (b := b) (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      gridAverageMax (b := b) (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let C := 128*(Real.exp 1)^2*L*min (∑ i, (δ i)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2)
    (stdGaussianE d).real {w | u ≤ V w-∫ z, V z ∂stdGaussianE d} ≤
      Real.exp (-u^2/(2*C)) := by
  intro δ V C
  exact (gaussian_grid_averaged_increment_subgaussian hb A x y e he hL hsize).measure_ge_le hu

/-- Forward increment: if the vector difference is supported on S and
bounded in modulus by a, the squared variance proxy uses card S. -/
theorem gaussian_grid_forward_increment_subgaussian {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (x y : Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    {L a K : ℝ} (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L)
    (S : Finset (Fin n)) (ha : 0 ≤ a)
    (hxy : ∀ j, |y j-x j| ≤ a) (hs : ∀ j ∉ S, y j-x j = 0)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    let V := fun w : GSpace d =>
      gridAverageMax (b := b) (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      gridAverageMax (b := b) (fun i => ∑ j, A i j*x j*w (e (i,j)))
    HasSubgaussianMGF (fun w => V w-∫ u, V u ∂stdGaussianE d)
      ⟨128*(Real.exp 1)^2*L*K^2*(S.card:ℝ)*a^2,by positivity⟩ (stdGaussianE d) := by
  intro V
  refine subgaussian_parameter_mono
    (gaussian_grid_averaged_increment_subgaussian hb A x y e he hL hsize) ?_
  apply NNReal.coe_le_coe.mp
  let δ := rowSquare A (fun j => y j-x j)
  change 128*(Real.exp 1)^2*L*min (∑ i, (δ i)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2) ≤ _
  have H := (min_le_left (∑ i, (δ i)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2)).trans
    (grid_forward_variance A (fun j => y j-x j) S ha hxy hs hcol)
  calc
    _ ≤ 128*(Real.exp 1)^2*L*(K^2*(S.card:ℝ)*a^2) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by change _ = 128*(Real.exp 1)^2*L*K^2*(S.card:ℝ)*a^2; ring

/-- Transposed increment: the same column energy bound of A yields the
variance proxy proportional to the number of groups instead of support size. -/
theorem gaussian_grid_transpose_increment_subgaussian {d m n b : ℕ} (hb : 0 < b)
    (A : Fin m → Fin n → ℝ) (x y : Fin m → ℝ)
    (e : Fin n × Fin m → Fin d) (he : Function.Injective e)
    {L a K : ℝ} (hL : 1 ≤ L) (hsize : (n:ℝ) ≤ Real.exp L)
    (ha : 0 ≤ a) (hxy : ∀ i, |y i-x i| ≤ a)
    (hcol : ∀ j, ∑ i, (A i j)^2 ≤ K^2) :
    let V := fun w : GSpace d =>
      gridAverageMax (b := b) (fun j => ∑ i, A i j*y i*w (e (j,i))) -
      gridAverageMax (b := b) (fun j => ∑ i, A i j*x i*w (e (j,i)))
    HasSubgaussianMGF (fun w => V w-∫ u, V u ∂stdGaussianE d)
      ⟨128*(Real.exp 1)^2*L*(b:ℝ)*K^2*a^2,by positivity⟩ (stdGaussianE d) := by
  intro V
  let B := fun j i => A i j
  let δ := rowSquare B (fun i => y i-x i)
  refine subgaussian_parameter_mono
    (gaussian_grid_averaged_increment_subgaussian hb B x y e he hL hsize) ?_
  apply NNReal.coe_le_coe.mp
  change 128*(Real.exp 1)^2*L*min (∑ j, (δ j)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2) ≤ _
  have Hδ (j : Fin n) : (δ j)^2 ≤ K^2*a^2 :=
    grid_transpose_variance A (fun i => y i-x i) ha hxy hcol j
  have hmax : absMaxOn Finset.univ δ ≤ Real.sqrt (K^2*a^2) := by
    apply absMaxOn_le _ _ (Real.sqrt_nonneg _)
    intro j _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Hδ j)
  have hsq := pow_le_pow_left₀ (absMaxOn_nonneg Finset.univ δ) hmax 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have H := (min_le_right (∑ j, (δ j)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2)).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (b:ℝ)))
  calc
    _ ≤ 128*(Real.exp 1)^2*L*((b:ℝ)*(K^2*a^2)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by change _ = 128*(Real.exp 1)^2*L*(b:ℝ)*K^2*a^2; ring

#print axioms gridAverageMax_mono
#print axioms gaussian_grid_averaged_increment_subgaussian
#print axioms gaussian_grid_averaged_increment_tail
#print axioms gaussian_grid_forward_increment_subgaussian
#print axioms gaussian_grid_transpose_increment_subgaussian
end
end APSS

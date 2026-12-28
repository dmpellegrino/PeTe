import APSS_GridBlockLaw

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- The r-th power of the finite maximum is controlled by the sum of the
r-th powers, with no cardinal factor. -/
theorem absMaxOn_rpow_le_sum {ι : Type*} (S : Finset ι) (z : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (absMaxOn S z)^r ≤ ∑ i ∈ S, |z i|^r := by
  let P := ∑ i ∈ S, |z i|^r
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have h : absMaxOn S z ≤ P^(1/r) := by
    apply absMaxOn_le _ _ (Real.rpow_nonneg hP _)
    intro i hi
    have hi' : |z i|^r ≤ P := Finset.single_le_sum (f := fun j => |z j|^r)
      (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) hi
    have H := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hi' (by positivity : 0 ≤ 1/r)
    rw [← Real.rpow_mul (abs_nonneg _),mul_one_div,div_self hr.ne',Real.rpow_one] at H
    exact H
  have H := Real.rpow_le_rpow (absMaxOn_nonneg _ _) h hr.le
  rwa [← Real.rpow_mul hP,one_div_mul_cancel hr.ne',Real.rpow_one] at H

/-- The absolute r-th moment of the difference of two finite maxima is
bounded by the corresponding sum of coordinate difference moments. -/
theorem absMaxOn_difference_moment {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Finset ι) (X Y : ι → Ω → ℝ)
    (hX : ∀ i ∈ S, Measurable (X i)) (hY : ∀ i ∈ S, Measurable (Y i))
    {r : ℝ} (hr : 0 < r)
    (hInt : ∀ i ∈ S, Integrable (fun w => |Y i w-X i w|^r) μ) :
    let V := fun w => absMaxOn S (fun i => Y i w)-absMaxOn S (fun i => X i w)
    Integrable (fun w => |V w|^r) μ ∧
      (∫ w, |V w|^r ∂μ) ≤ ∑ i ∈ S, (∫ w, |Y i w-X i w|^r ∂μ) := by
  intro V
  let P := fun w => ∑ i ∈ S, |Y i w-X i w|^r
  have hP : Integrable P μ := integrable_finsetSum _ hInt
  have hV : Measurable V := (measurable_absMaxOn _ _ hY).sub (measurable_absMaxOn _ _ hX)
  have hpow : Measurable (fun w => |V w|^r) := hV.abs.pow_const _
  have hdom (w : Ω) : |V w|^r ≤ P w :=
    (Real.rpow_le_rpow (abs_nonneg _) (absMaxOn_sub_le S (fun i => X i w) (fun i => Y i w)) hr.le).trans
      (absMaxOn_rpow_le_sum S (fun i => Y i w-X i w) hr)
  have hI := hP.mono' hpow.aestronglyMeasurable (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hdom w)
  refine ⟨hI,?_⟩
  have H := integral_mono hI hP hdom
  rw [show (∫ w, P w ∂μ) = ∑ i ∈ S, (∫ w, |Y i w-X i w|^r ∂μ) from integral_finsetSum _ hInt] at H
  exact H

/-- Concrete Gaussian row increments on a common Euclidean Gaussian space:
both integrability and the exact absolute moment. -/
theorem gaussian_grid_increment_moment {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (i : Fin m) {r : ℝ} (hr : 0 ≤ r) :
    let Z := fun w : GSpace d =>
      (∑ j, A i j*y j*w (e (i,j))) - (∑ j, A i j*x j*w (e (i,j)))
    Integrable (fun w => |Z w|^r) (stdGaussianE d) ∧
      (∫ w, |Z w|^r ∂stdGaussianE d) =
        (rowSquare A (fun j => y j-x j) i)^r *
          (∫ a, |a|^r ∂gaussianReal 0 1) := by
  intro Z
  let g := fun j : Fin n => fun w : GSpace d => w (e (i,j))
  have hind : iIndepFun g (stdGaussianE d) :=
    (stdGaussianE_coord_independent d).precomp
      (show Function.Injective (fun j : Fin n => e (i,j)) from
        fun a b hab => congrArg Prod.snd (he hab))
  have hg (j : Fin n) : (stdGaussianE d).map (g j) = gaussianReal 0 1 :=
    stdGaussianE_coord_law d (e (i,j))
  have hZ : Z = fun w => ∑ j, A i j*(y j-x j)*g j w := by
    funext w
    dsimp [Z,g]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hZ]
  exact ⟨gaussian_weighted_power_integrable hind hg _ hr,
    gaussian_weighted_power_integral hind hg _ r hr⟩

/-- For the difference of block maxima, the Gaussian moment estimate depends
only on the largest row increment standard deviation in the block. -/
theorem gaussian_grid_block_moment {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (S : Finset (Fin m)) {r : ℝ} (hr : 0 < r) :
    let V := fun w : GSpace d =>
      absMaxOn S (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      absMaxOn S (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let β := absMaxOn S (rowSquare A (fun j => y j-x j))
    Integrable (fun w => |V w|^r) (stdGaussianE d) ∧
      (∫ w, |V w|^r ∂stdGaussianE d) ≤
        (S.card:ℝ)*β^r*(∫ a, |a|^r ∂gaussianReal 0 1) := by
  intro V β
  have H (i : Fin m) := gaussian_grid_increment_moment A x y e he i hr.le
  obtain ⟨hi,hm⟩ := absMaxOn_difference_moment (stdGaussianE d) S
    (fun i w => ∑ j, A i j*x j*w (e (i,j)))
    (fun i w => ∑ j, A i j*y j*w (e (i,j)))
    (fun i _ => by fun_prop) (fun i _ => by fun_prop) hr (fun i _ => (H i).1)
  refine ⟨hi,hm.trans ?_⟩
  have hJ : 0 ≤ ∫ a, |a|^r ∂gaussianReal 0 1 := integral_nonneg fun a => Real.rpow_nonneg (abs_nonneg _) _
  calc
    _ = ∑ i ∈ S, (rowSquare A (fun j => y j-x j) i)^r * (∫ a, |a|^r ∂gaussianReal 0 1) :=
      Finset.sum_congr rfl fun i _ => (H i).2
    _ ≤ ∑ _i ∈ S, β^r*(∫ a, |a|^r ∂gaussianReal 0 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hδ : 0 ≤ rowSquare A (fun j => y j-x j) i := by unfold rowSquare; positivity
      have hβ := abs_le_absMaxOn S (rowSquare A (fun j => y j-x j)) hi
      rw [abs_of_nonneg hδ] at hβ
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hβ hr.le) hJ
    _ = _ := by simp; ring

#print axioms absMaxOn_rpow_le_sum
#print axioms absMaxOn_difference_moment
#print axioms gaussian_grid_increment_moment
#print axioms gaussian_grid_block_moment
end
end APSS

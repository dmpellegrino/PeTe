import APSS_GridIncrementMGF
import Mathlib.Analysis.Convex.Jensen

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Convex combinations of sub-Gaussian variables with a common variance
proxy are sub-Gaussian with the same proxy; independence is not needed. -/
theorem subgaussian_weighted_average {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (S : Finset ι) (X : ι → Ω → ℝ) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (has : ∑ i ∈ S, a i = 1)
    {c : ℝ≥0} (hX : ∀ i ∈ S, HasSubgaussianMGF (X i) c μ) :
    HasSubgaussianMGF (fun w => ∑ i ∈ S, a i*X i w) c μ := by
  let G := fun t w => ∑ i ∈ S, a i*Real.exp (t*X i w)
  have hGi (t : ℝ) : Integrable (G t) μ :=
    integrable_finsetSum _ fun i hi => ((hX i hi).integrable_exp_mul t).const_mul (a i)
  have hdom (t : ℝ) (w : Ω) : Real.exp (t*(∑ i ∈ S, a i*X i w)) ≤ G t w := by
    have H := convexOn_exp.map_sum_le (t := S) (w := a)
      (p := fun i => t*X i w) ha has (fun i _ => Set.mem_univ _)
    simp only [smul_eq_mul] at H
    have he : t*(∑ i ∈ S, a i*X i w) = ∑ i ∈ S, a i*(t*X i w) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact H
  have hMi : AEStronglyMeasurable (fun w => ∑ i ∈ S, a i*X i w) μ := by
    rw [show (fun w => ∑ i ∈ S, a i*X i w) = ∑ i ∈ S, (fun w => a i*X i w) from by
      funext w; rw [Finset.sum_apply]]
    exact Finset.aestronglyMeasurable_sum S (fun i hi => (hX i hi).aestronglyMeasurable.const_mul _)
  have hi (t : ℝ) : Integrable (fun w => Real.exp (t*(∑ i ∈ S, a i*X i w))) μ :=
    (hGi t).mono' ((Real.continuous_exp.comp_aestronglyMeasurable (hMi.const_mul t)))
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdom t w)
  refine ⟨hi,fun t => ?_⟩
  unfold mgf
  have H := integral_mono (hi t) (hGi t) (hdom t)
  dsimp [G] at H
  rw [integral_finsetSum _ (fun i hi => ((hX i hi).integrable_exp_mul t).const_mul (a i))] at H
  simp_rw [integral_const_mul] at H
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ S, a i*Real.exp ((c:ℝ)*t^2/2) := Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left ((hX i hi).mgf_le t) (ha i hi)
    _ = _ := by rw [← Finset.sum_mul,has,one_mul]

/-- For each partition the centered sum of block increments is sub-Gaussian.
The variance proxy uses the smaller of the two available squared-energy
bounds, not the number of partition blocks times total energy. -/
theorem gaussian_grid_partition_subgaussian {d m n b : ℕ}
    (A : Fin m → Fin n → ℝ) (x y : Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (π : Fin m → Fin b) {L : ℝ} (hL : 1 ≤ L) (hsize : (m:ℝ) ≤ Real.exp L) :
    let δ := rowSquare A (fun j => y j-x j)
    let V := fun w : GSpace d =>
      blockMaxSum π (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      blockMaxSum π (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let C := 128*(Real.exp 1)^2*L*min (∑ i, (δ i)^2) ((b:ℝ)*(absMaxOn Finset.univ δ)^2)
    HasSubgaussianMGF (fun w => V w-∫ u, V u ∂stdGaussianE d) ⟨C,by positivity⟩ (stdGaussianE d) := by
  intro δ V C
  let μ := stdGaussianE d
  let X := fun i (w : GSpace d) => ∑ j, A i j*x j*w (e (i,j))
  let Y := fun i (w : GSpace d) => ∑ j, A i j*y j*w (e (i,j))
  let Vh := fun h w => absMaxOn (gridBlock π h) (fun i => Y i w) -
      absMaxOn (gridBlock π h) (fun i => X i w)
  let Uh := fun h w => Vh h w-∫ u, Vh h u ∂μ
  let c : Fin b → ℝ≥0 := fun h => (⟨128*(Real.exp 1)^2*(absMaxOn (gridBlock π h) δ)^2*L,by positivity⟩ : ℝ≥0)
  have hVh : iIndepFun Vh μ :=
    independent_grid_block_differences μ X Y (fun i => by dsimp [X]; fun_prop)
      (fun i => by dsimp [Y]; fun_prop) (gaussian_grid_pairs_independent A x y e he) π
  have hUh : iIndepFun Uh μ := hVh.comp (fun h z => z-∫ u, Vh h u ∂μ)
      (fun h => measurable_id.sub measurable_const)
  have hcard (h : Fin b) : ((gridBlock π h).card:ℝ) ≤ Real.exp L := by
    apply le_trans _ hsize
    have H : (gridBlock π h).card ≤ m := by simpa using Finset.card_le_univ (gridBlock π h)
    exact_mod_cast H
  have hG (h : Fin b) : HasSubgaussianMGF (Uh h) (c h) μ :=
    gaussian_grid_block_subgaussian A x y e he (gridBlock π h) hL (hcard h)
  have hVi (h : Fin b) : Integrable (Vh h) μ := by
    have H := gaussian_grid_block_centered_norm A x y e he (gridBlock π h) (s := 1)
      (by norm_num) hL (hcard h)
    exact memLp_one_iff_integrable.mp (by simpa using H.1)
  have hs := HasSubgaussianMGF.sum_of_iIndepFun hUh (s := Finset.univ) (fun h _ => hG h)
  have hC : (∑ h, c h) ≤ (⟨C,by dsimp [C]; positivity⟩ : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    change ((∑ h, c h : ℝ≥0):ℝ) ≤ C
    rw [NNReal.coe_sum]
    change (∑ h, 128*(Real.exp 1)^2*(absMaxOn (gridBlock π h) δ)^2*L) ≤ C
    have hh : ∑ h, 128*(Real.exp 1)^2*(absMaxOn (gridBlock π h) δ)^2*L =
        128*(Real.exp 1)^2*L*(∑ h, (absMaxOn (gridBlock π h) δ)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      ring
    rw [hh]
    have Hb := blockMax_energy_min π δ
    rw [Fintype.card_fin] at Hb
    exact mul_le_mul_of_nonneg_left Hb (by positivity)
  have H := subgaussian_parameter_mono hs hC
  have hVeq : V = fun w => ∑ h, Vh h w := by
    funext w
    dsimp [V,Vh,X,Y,blockMaxSum]
    rw [Finset.sum_sub_distrib]
  apply H.congr
  filter_upwards [] with w
  simp only [Uh,Finset.sum_sub_distrib,hVeq]
  change _ = _ - ∫ u, ∑ h, Vh h u ∂μ
  rw [integral_finsetSum _ (fun h _ => hVi h)]

#print axioms subgaussian_weighted_average
#print axioms gaussian_grid_partition_subgaussian
end
end APSS

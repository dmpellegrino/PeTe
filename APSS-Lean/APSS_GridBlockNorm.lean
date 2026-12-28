import APSS_GridBlockMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- Real-valued Lp norms are monotone in their finite positive exponent
on a probability space, for a variable in the larger Lp space. -/
theorem grid_lpNorm_mono_exponent {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {s r : ℝ≥0∞}
    (h : s ≤ r) (hf : MemLp f r μ) :
    lpNorm f s μ ≤ lpNorm f r μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable,← toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h hf.aestronglyMeasurable)

/-- Centering a real Lp random variable on a probability space costs at most
a factor two. -/
theorem grid_lpNorm_center {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {s : ℝ≥0∞}
    (hs : 1 ≤ s) (hf : MemLp f s μ) :
    lpNorm (fun w => f w-∫ u, f u ∂μ) s μ ≤ 2*lpNorm f s μ := by
  have hs0 : s ≠ 0 := by positivity
  have h1 := grid_lpNorm_mono_exponent hs hf
  rw [lpNorm_one_eq_integral_norm hf.aestronglyMeasurable] at h1
  have hmean : |∫ w, f w ∂μ| ≤ lpNorm f s μ := by
    have H : |∫ w, f w ∂μ| ≤ ∫ w, ‖f w‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm f : ‖∫ w, f w ∂μ‖ ≤ ∫ w, ‖f w‖ ∂μ)
    exact H.trans h1
  have H := lpNorm_sub_le hf (g := fun _ => ∫ u, f u ∂μ) hs
  rw [lpNorm_const hs0 (IsProbabilityMeasure.ne_zero μ)] at H
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, Real.one_rpow, mul_one, Real.norm_eq_abs] at H
  exact H.trans (by linarith)

/-- From the Gaussian block moment estimate to the needed logarithmic
bound for all centered Ls norms. L is any number >= 1 with card S <= exp L. -/
theorem gaussian_grid_block_centered_norm {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    (S : Finset (Fin m)) {s L : ℝ} (hs : 1 ≤ s) (hL : 1 ≤ L)
    (hsize : (S.card:ℝ) ≤ Real.exp L) :
    let V := fun w : GSpace d =>
      absMaxOn S (fun i => ∑ j, A i j*y j*w (e (i,j))) -
      absMaxOn S (fun i => ∑ j, A i j*x j*w (e (i,j)))
    let β := absMaxOn S (rowSquare A (fun j => y j-x j))
    MemLp V (ENNReal.ofReal s) (stdGaussianE d) ∧
    lpNorm (fun w => V w-∫ u, V u ∂stdGaussianE d)
      (ENNReal.ofReal s) (stdGaussianE d) ≤ 4*Real.exp 1*β*Real.sqrt (s*L) := by
  intro V β
  let μ := stdGaussianE d
  let r := s*L
  have hs0 : 0 < s := by linarith
  have hr : 1 ≤ r := by dsimp [r]; nlinarith
  have hr0 : 0 < r := by linarith
  have hsr : s ≤ r := by dsimp [r]; nlinarith
  have hβ : 0 ≤ β := absMaxOn_nonneg _ _
  have hV : Measurable V := (measurable_absMaxOn _ _ (fun i _ => by fun_prop)).sub
      (measurable_absMaxOn _ _ (fun i _ => by fun_prop))
  obtain ⟨hi,hm⟩ := gaussian_grid_block_moment A x y e he S hr0
  change Integrable (fun w => |V w|^r) μ at hi
  change (∫ w, |V w|^r ∂μ) ≤ (S.card:ℝ)*β^r*(∫ a, |a|^r ∂gaussianReal 0 1) at hm
  have hmem : MemLp V (ENNReal.ofReal r) μ := by
    apply (integrable_norm_rpow_iff hV.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top).1
    simpa only [ENNReal.toReal_ofReal hr0.le,Real.norm_eq_abs] using hi
  have hle : ENNReal.ofReal s ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hsr
  have hmems := hmem.mono_exponent hle
  have hN : (S.card:ℝ)^(1/r) ≤ Real.exp 1 := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (S.card:ℝ)) hsize
      (by positivity : 0 ≤ 1/r)
    rw [← Real.exp_mul] at H
    refine H.trans (Real.exp_le_exp.mpr ?_)
    rw [mul_one_div]
    exact (div_le_iff₀ hr0).mpr (by dsimp [r]; nlinarith)
  have hnorm : lpNorm V (ENNReal.ofReal r) μ ≤ 2*Real.exp 1*β*Real.sqrt r := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr0)
      ENNReal.ofReal_ne_top hV.aestronglyMeasurable,ENNReal.toReal_ofReal hr0.le]
    simp only [Real.norm_eq_abs,← one_div]
    have H := Real.rpow_le_rpow (integral_nonneg fun w => Real.rpow_nonneg (abs_nonneg _) _) hm
      (by positivity : 0 ≤ 1/r)
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun a => Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hβ _), ← Real.rpow_mul hβ,
      mul_one_div,div_self hr0.ne',Real.rpow_one] at H
    change _ ≤ ((S.card:ℝ)^(1/r)*β)*gaussianMomentFactor r at H
    refine H.trans ?_
    calc
      _ ≤ (Real.exp 1*β)*(2*Real.sqrt r) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hN hβ)
          (gaussianMomentFactor_le_two_sqrt hr) (gaussianMomentFactor_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hmems,?_⟩
  have hs1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal s := by exact_mod_cast ENNReal.ofReal_le_ofReal hs
  calc
    _ ≤ 2*lpNorm V (ENNReal.ofReal s) μ := grid_lpNorm_center hs1 hmems
    _ ≤ 2*lpNorm V (ENNReal.ofReal r) μ :=
      mul_le_mul_of_nonneg_left (grid_lpNorm_mono_exponent hle hmem) (by norm_num)
    _ ≤ 2*(2*Real.exp 1*β*Real.sqrt r) := mul_le_mul_of_nonneg_left hnorm (by norm_num)
    _ = _ := by dsimp [r]; ring

#print axioms grid_lpNorm_mono_exponent
#print axioms grid_lpNorm_center
#print axioms gaussian_grid_block_centered_norm
end
end APSS

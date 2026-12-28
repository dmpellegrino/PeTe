import FarmerJohnson.IntegralDerivativeTrace
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Explicit compactly supported radial C¹ cutoffs for turning a trace
inequality into an ordinary integral inequality, without sphere measure. -/
open scoped BigOperators
open Filter Topology
namespace FarmerJohnson.IntegralBlock
noncomputable section

def posSq (t : ℝ) : ℝ := (max t 0)^2

theorem posSq_hasDerivAt (t : ℝ) : HasDerivAt posSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le]
    have he : posSq =ᶠ[𝓝 t] fun _ : ℝ => 0 := by
      filter_upwards [eventually_lt_nhds h] with s hs
      simp [posSq,max_eq_right hs.le]
    rw [he.hasDerivAt_iff]
    simpa using hasDerivAt_const t (0:ℝ)
  · simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope]
    have hlim : Tendsto (fun s : ℝ => max s 0) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa using ((continuous_id.max continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds : Tendsto (fun s : ℝ => max s 0) (𝓝[≠] (0:ℝ)) (𝓝 (max 0 0)))
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    unfold slope posSq
    simp only [max_self, zero_pow (by decide : 2 ≠ 0), sub_zero, smul_eq_mul]
    rcases lt_or_gt_of_ne hs' with h | h
    · simp [max_eq_right h.le]
    · rw [max_eq_left h.le]
      field_simp
      ring
  · rw [max_eq_left h.le]
    have he : posSq =ᶠ[𝓝 t] fun s : ℝ => s^2 := by
      filter_upwards [eventually_gt_nhds h] with s hs
      simp [posSq,max_eq_left hs.le]
    rw [he.hasDerivAt_iff]
    convert (hasDerivAt_pow 2 t) using 1; ring

theorem posSq_contDiff : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (posSq_hasDerivAt x).differentiableAt, ?_⟩
  have he : deriv posSq = fun s => 2*max s 0 := funext (fun s => (posSq_hasDerivAt s).deriv)
  rw [he]
  exact continuous_const.mul (continuous_id.max continuous_const)

def radialCutoff (a s : ℝ) : ℝ :=
  posSq (1-s) - 2*posSq ((a+1)/2-s) + posSq (a-s)

def radialWeight (a s : ℝ) : ℝ :=
  4*(max (1-s) 0 - 2*max ((a+1)/2-s) 0 + max (a-s) 0)

theorem radialCutoff_hasDerivAt (a s : ℝ) :
    HasDerivAt (radialCutoff a) (-radialWeight a s/2) s := by
  have h (c : ℝ) : HasDerivAt (fun s : ℝ => posSq (c-s))
      (-2*max (c-s) 0) s := by
    convert (posSq_hasDerivAt (c-s)).comp s ((hasDerivAt_const s c).sub (hasDerivAt_id s)) using 1; ring
  convert ((h 1).sub ((h ((a+1)/2)).const_mul 2)).add (h a) using 1;
    simp [radialCutoff,radialWeight]; ring

theorem radialWeight_nonneg (a s : ℝ) (ha : a ≤ 1) : 0 ≤ radialWeight a s := by
  unfold radialWeight
  rcases le_total s a with hs | hs
  · rw [max_eq_left (by linarith : 0 ≤ 1-s),
        max_eq_left (by linarith : 0 ≤ (a+1)/2-s),max_eq_left (by linarith : 0 ≤ a-s)]
    ring_nf
    norm_num
  · rcases le_total s ((a+1)/2) with h | h
    · rw [max_eq_left (by linarith : 0 ≤ 1-s),
        max_eq_left (by linarith : 0 ≤ (a+1)/2-s),max_eq_right (by linarith : a-s ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : (a+1)/2-s ≤ 0),max_eq_right (by linarith : a-s ≤ 0)]
      linarith [le_max_right (1-s) 0]

theorem radialWeight_zero_inner (a s : ℝ) (ha : a ≤ 1) (hs : s ≤ a) :
    radialWeight a s = 0 := by
  unfold radialWeight
  rw [max_eq_left (by linarith : 0 ≤ 1-s),
    max_eq_left (by linarith : 0 ≤ (a+1)/2-s),max_eq_left (by linarith : 0 ≤ a-s)]
  ring

theorem radialWeight_zero_outer (a s : ℝ) (ha : a ≤ 1) (hs : 1 ≤ s) :
    radialWeight a s = 0 := by
  simp [radialWeight,max_eq_right (by linarith : 1-s ≤ 0),
    max_eq_right (by linarith : (a+1)/2-s ≤ 0),max_eq_right (by linarith : a-s ≤ 0)]

theorem radialCutoff_zero_outer (a s : ℝ) (ha : a ≤ 1) (hs : 1 ≤ s) :
    radialCutoff a s = 0 := by
  simp [radialCutoff,posSq,max_eq_right (by linarith : 1-s ≤ 0),
    max_eq_right (by linarith : (a+1)/2-s ≤ 0),max_eq_right (by linarith : a-s ≤ 0)]

theorem radialCutoff_inner (a s : ℝ) (ha : a ≤ 1) (hs : s ≤ a) :
    radialCutoff a s = (1-a)^2/2 := by
  unfold radialCutoff posSq
  rw [max_eq_left (by linarith : 0 ≤ 1-s),
    max_eq_left (by linarith : 0 ≤ (a+1)/2-s),max_eq_left (by linarith : 0 ≤ a-s)]
  ring

theorem radialCutoff_nonneg (a s : ℝ) (ha : a ≤ 1) : 0 ≤ radialCutoff a s := by
  by_cases hs : s ≤ a
  · rw [radialCutoff_inner _ _ ha hs]
    positivity
  by_cases h1 : 1 ≤ s
  · rw [radialCutoff_zero_outer _ _ ha h1]
  unfold radialCutoff posSq
  rw [max_eq_left (by linarith : 0 ≤ 1-s),max_eq_right (by linarith : a-s ≤ 0)]
  by_cases h : s ≤ (a+1)/2
  · rw [max_eq_left (by linarith : 0 ≤ (a+1)/2-s)]
    have hh : 0 ≤ (a+1)/2-s := by linarith
    have hle : 2*((a+1)/2-s) ≤ 1-s := by linarith
    nlinarith [sq_nonneg ((a+1)/2-s),
      mul_nonneg hh (show 0 ≤ 1-s-2*((a+1)/2-s) by linarith),
      sq_nonneg (1-s-2*((a+1)/2-s))]
  · rw [max_eq_right (by linarith : (a+1)/2-s ≤ 0)]
    simp
    positivity

theorem radialCutoff_contDiff (a : ℝ) : ContDiff ℝ 1 (radialCutoff a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (radialCutoff_hasDerivAt a x).differentiableAt, ?_⟩
  have he : deriv (radialCutoff a) = fun s => -radialWeight a s/2 :=
    funext (fun s => (radialCutoff_hasDerivAt a s).deriv)
  rw [he]
  unfold radialWeight
  fun_prop

theorem radialWeight_continuous (a : ℝ) : Continuous (radialWeight a) := by
  unfold radialWeight
  fun_prop

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.posSq_hasDerivAt
#print axioms FarmerJohnson.IntegralBlock.posSq_contDiff
#print axioms FarmerJohnson.IntegralBlock.radialCutoff_hasDerivAt
#print axioms FarmerJohnson.IntegralBlock.radialWeight_nonneg
#print axioms FarmerJohnson.IntegralBlock.radialWeight_zero_inner
#print axioms FarmerJohnson.IntegralBlock.radialWeight_zero_outer
#print axioms FarmerJohnson.IntegralBlock.radialCutoff_zero_outer
#print axioms FarmerJohnson.IntegralBlock.radialCutoff_inner
#print axioms FarmerJohnson.IntegralBlock.radialCutoff_nonneg
#print axioms FarmerJohnson.IntegralBlock.radialCutoff_contDiff
#print axioms FarmerJohnson.IntegralBlock.radialWeight_continuous

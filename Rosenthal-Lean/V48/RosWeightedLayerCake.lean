import RosWeightedBalancedExistence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Finset MeasureTheory
namespace RosWeighted
noncomputable section

/-- The weighted finite tail function, set to zero on the negative half-line. -/
def weightedTail {I : Type} [Fintype I] (w f : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Set.Ioc 0 (f i)).indicator (fun _ : ℝ => w i) t

theorem integrable_weightedTail {I : Type} [Fintype I] (w f : I → ℝ) :
    Integrable (weightedTail w f) := by
  unfold weightedTail
  apply integrable_finset_sum
  intro i hi
  rw [integrable_indicator_iff measurableSet_Ioc, integrableOn_const]
  exact Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

theorem integral_weightedTail {I : Type} [Fintype I] (w f : I → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    (∫ t : ℝ, weightedTail w f t) = ∑ i, w i*f i := by
  unfold weightedTail
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro i hi
    rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc,
      sub_zero, max_eq_left (hf i), smul_eq_mul, mul_comm]
  · intro i hi
    rw [integrable_indicator_iff measurableSet_Ioc, integrableOn_const]
    exact Or.inr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

theorem weightedTail_eq_filter {I : Type} [Fintype I] [DecidableEq I]
    (w f : I → ℝ) (t : ℝ) (ht : 0 < t) :
    weightedTail w f t = ∑ i ∈ univ.filter (fun i => t ≤ f i), w i := by
  classical
  rw [weightedTail, sum_filter]
  apply sum_congr rfl
  intro i hi
  simp [Set.indicator, Set.mem_Ioc, ht]

/-- Finite layer-cake comparison with two weighted dominating families.
No measurability or integrability assumptions on the finite arrays are
needed, and the coefficients may depend on the list. -/
theorem layercake_compare {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (w f : I → ℝ) (v g : A → ℝ) (z h : B → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (H : ∀ t > 0, weightedTail w f t ≤ weightedTail v g t + weightedTail z h t) :
    ∑ i, w i*f i ≤ (∑ i, v i*g i) + ∑ i, z i*h i := by
  have hm : weightedTail w f ≤ fun t => weightedTail v g t + weightedTail z h t := by
    intro t
    by_cases ht : 0 < t
    · exact H t ht
    · simp [weightedTail, Set.indicator, Set.mem_Ioc, ht]
  have hi := integral_mono (integrable_weightedTail w f)
    ((integrable_weightedTail v g).add (integrable_weightedTail z h)) hm
  change (∫ x : ℝ, weightedTail w f x) ≤ (∫ x : ℝ, weightedTail v g x + weightedTail z h x) at hi
  rw [integral_add (integrable_weightedTail v g) (integrable_weightedTail z h),
    integral_weightedTail w f hf, integral_weightedTail v g hg, integral_weightedTail z h hh] at hi
  exact hi

#print axioms layercake_compare
end
end RosWeighted

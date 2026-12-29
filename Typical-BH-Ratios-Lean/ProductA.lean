import Ratios
import Mathlib.Probability.ProductMeasure
open MeasureTheory Filter
namespace TypicalBH.Radial
noncomputable section
variable {d : ℕ → ℕ} (Λ : ∀ m, Finset (Fin (d m) → ℕ)) [∀ m, Nonempty ↥(Λ m)]

def sphereLaw (m : ℕ) : Measure (S (Coeff (Λ m))) :=
  uniformSphere (volume : Measure (Coeff (Λ m)))
instance (m : ℕ) : IsProbabilityMeasure (sphereLaw Λ m) := by
  unfold sphereLaw
  rw [← gaussian_direction]
  exact Measure.isProbabilityMeasure_map measurable_direction.aemeasurable

/-- Theorem A (1.2), allowing the uniform tail estimate to start at any degree. -/
theorem productContractive {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ m in atTop, sphereTail (Λ m) m 1 ≤ C * Real.log m / (m : ℝ)^2) :
    Measure.infinitePi (sphereLaw Λ)
      {x | ∀ᶠ m in atTop, sphereRatio m (x m) ≤ 1} = 1 := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  let R : ℕ → (∀ m, S (Coeff (Λ m))) → ℝ :=
    fun m x => if k ≤ m then sphereRatio m (x m) else 0
  have he : {x | ∀ᶠ m in atTop, sphereRatio m (x m) ≤ 1} =
      {x | ∀ᶠ m in atTop, R m x ≤ 1} := by
    ext x
    change (∀ᶠ m in atTop, sphereRatio m (x m) ≤ 1) ↔ _
    apply eventually_congr
    filter_upwards [eventually_ge_atTop k] with m hm
    simp [R,hm]
  rw [he]
  apply eventuallyContractive R C
  intro m hm
  by_cases hmk : k ≤ m
  · have hf := Measure.map_apply (μ := Measure.infinitePi (sphereLaw Λ))
      (measurable_pi_apply m)
      (measurableSet_lt (measurable_const (a := (1:ℝ))) (measurable_sphereRatio (Λ := Λ m) m))
    rw [Measure.infinitePi_map_eval] at hf
    simp only [R, if_pos hmk]
    exact (congrArg ENNReal.toReal hf.symm).le.trans (hk m hmk)
  · have hl : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    simp only [R, if_neg hmk, not_lt.mpr zero_le_one, Set.ofPred_false, measure_empty,
      ENNReal.toReal_zero]
    positivity
#print axioms productContractive
end
end TypicalBH.Radial


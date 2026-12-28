import FarmerJohnson.MeasuredL1Dimension

/-! Exact finite/infinite dimensional classification for scalar L₁ domains. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal ContDiff
namespace FarmerJohnson.DR
open Summing BlockGluing
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem writeCLM_isometry (E : ℕ → Set Ω) (hE : ∀ j, MeasurableSet (E j))
    (hfinite : ∀ j, μ (E j) ≠ ⊤) (hpositive : ∀ j, μ (E j) ≠ 0)
    (hdis : Pairwise (fun i j => Disjoint (E i) (E j))) :
    Isometry (writeCLM μ E hE hfinite hpositive) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply le_antisymm
  · simpa only [NNReal.coe_one,one_mul] using
      (writeCLM_lipschitz μ E hE hfinite hpositive).dist_le_mul x y
  · have h := (readCLM_lipschitz μ E hE hdis).dist_le_mul
      (writeCLM μ E hE hfinite hpositive x) (writeCLM μ E hE hfinite hpositive y)
    simpa only [read_write μ E hE hfinite hpositive hdis,NNReal.coe_one,one_mul] using h

theorem measuredL1_all_lipschitz_summing_iff (p : ℝ) (hp : 1 ≤ p) :
    (∀ (F : MeasureL1 μ → Y) (L : ℝ≥0), LipschitzWith L F → IsLipschitzPSumming F p) ↔
      FiniteDimensional ℝ (MeasureL1 μ) ∨ FiniteDimensional ℝ Y := by
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    obtain ⟨F,_,hF,_,hFtop⟩ := exists_infinite_measuredL1_smooth_failure μ hn.1 hn.2
    obtain ⟨C,hC,hA⟩ := h F 1 hF
    have hle := piLExtended_le_of_admissible F p C hC hA
    rw [hFtop p hp] at hle
    exact ENNReal.ofReal_ne_top (top_unique hle)
  · rintro (hX|hY) F L hF
    · letI := hX
      exact summing_of_finiteDimensional_source F L hF p hp
    · letI := hY
      exact summing_of_finiteDimensional_target F L hF p hp

#print axioms FarmerJohnson.DR.writeCLM_isometry
#print axioms FarmerJohnson.DR.measuredL1_all_lipschitz_summing_iff
end FarmerJohnson.DR

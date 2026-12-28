import APSS_SectionCPoneD2
import APSS_SectionInfinityNorms
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- All three exact manuscript criteria, including the redundant D2. -/
theorem theoremC_pone_subquadratic_exact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq : 1 < q) (hq2 : q < 2) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) 1 q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤ ∧
    infiniteSectionNormToInfinity (fun j i => (A i j)^2) ((q/(q-1))/2) < ⊤ ∧
    infiniteRankedColumnValue A (2*q/(2-q)) < ⊤ := by
  rw [theoremC_pone_subquadratic_iff μ A g hg hind hlaw hq hq2]
  exact ⟨fun ⟨hD,hL⟩ => ⟨hD,theoremC_pone_subquadratic_D2 hq hq2 A hL,hL⟩,
    fun ⟨hD,_,hL⟩ => ⟨hD,hL⟩⟩

/-- All three crossing conditions at p=1, unconditionally for q≥2. -/
theorem theoremC_pone_crossing_exact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {q : ℝ} (hq2 : 2 ≤ q) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) 1 q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (1/2) (q/2) < ⊤ ∧
    infiniteSectionNormToInfinity (fun j i => (A i j)^2) ((q/(q-1))/2) < ⊤ ∧
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  rw [theoremC_pone_crossing_iff μ A g hg hind hlaw hq2]
  exact ⟨fun ⟨hD,hL⟩ => ⟨hD,theoremC_pone_crossing_D2 hq2 A hD,hL⟩,
    fun ⟨hD,_,hL⟩ => ⟨hD,hL⟩⟩

#print axioms theoremC_pone_subquadratic_exact_iff
#print axioms theoremC_pone_crossing_exact_iff
end
end APSS

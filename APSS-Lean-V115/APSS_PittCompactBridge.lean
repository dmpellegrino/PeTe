import APSS_ProbabilisticPittComplete
import APSS_PittOperator
import APSS_PittOperatorInput
import APSS_PittGaussianIff
import Mathlib.Analysis.Normed.Operator.Compact.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Probabilistic Pitt in the manuscript's operator language, once classical
Pitt compactness is established:
the deterministic input is a bounded linear map between sequence spaces;
almost every matrix realization defines a bounded linear map, whose norm equals
the extended finite-section norm. -/
theorem pitt_probabilistic_compact_of_classical {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hclassical : ∀ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q), IsCompactOperator R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
      (Z : ℕ → ℕ → Ω → ℝ) (K : ℝ),
      0 ≤ K →
      (∀ i j, Measurable (Z i j)) →
      iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
      (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
      (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
      (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
      let M := fun (ω : Ω) (i j : ℕ) => T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * Z i j ω
      (∫⁻ ω, infiniteSectionNorm (M ω) p q ∂μ)
        ≤ (∫⁻ ω, infiniteSectionNorm (M ω) p q ^ (absorptionExponent p q) ∂μ)^(1/(absorptionExponent p q)) ∧
      (∫⁻ ω, infiniteSectionNorm (M ω) p q ^ (absorptionExponent p q) ∂μ)^(1/(absorptionExponent p q))
        ≤ ENNReal.ofReal (C*K*‖T‖) ∧
      (∀ᵐ ω ∂μ, ∃ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
        IsCompactOperator R ∧ infiniteSectionNorm (M ω) p q = ENNReal.ofReal ‖R‖ ∧ ∀ x i, R x i = ∑' j, M ω i j * x j) := by

  obtain ⟨C,hC,H⟩ := pitt_probabilistic_clm hq hqp
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ T Z K hK hm hind hi hZ hc
  obtain ⟨h₁,h₂,hbound⟩ := H Ω μ T Z K hK hm hind hi hZ hc
  refine ⟨h₁,h₂,?_⟩
  filter_upwards [hbound] with ω hω
  obtain ⟨R,hR,hform⟩ := hω
  exact ⟨R,hclassical R,hR,hform⟩

#print axioms pitt_probabilistic_compact_of_classical
end
end APSS

import APSS_PittCompactBridge
import APSS_ClassicalPitt
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace APSS
noncomputable section
/-- The full probabilistic Pitt compactness conclusion and both norm inequalities.
the deterministic input is a bounded linear map between sequence spaces;
almost every matrix realization defines a bounded linear map, whose norm equals
the extended finite-section norm. -/
theorem pitt_probabilistic_compact {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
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

  exact pitt_probabilistic_compact_of_classical hq hqp (pitt_classical_compact hq hqp)

/-- Gaussian randomization preserves compactness of every fixed bounded operator
exactly in the strict Pitt range. -/
theorem pitt_gaussian_preserves_compact_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    (∀ (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)),
      ∀ᵐ ω ∂μ, ∃ R : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
        lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
        IsCompactOperator R ∧
        ∀ x i, R x i = ∑' j, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * g i j ω * x j) ↔
    q < p := by
  constructor
  · intro H
    apply (pitt_gaussian_preserves_bounded_iff μ g hg hind hlaw hp hq).mp
    intro T
    filter_upwards [H T] with ω hω
    obtain ⟨R,_,hR⟩ := hω
    exact ⟨R,hR⟩
  · intro h T
    filter_upwards [pitt_gaussian_preserves_bounded μ g hg hind hlaw hq h T] with ω hω
    obtain ⟨R,hR⟩ := hω
    exact ⟨R,pitt_classical_compact hq h R,hR⟩

#print axioms pitt_probabilistic_compact
#print axioms pitt_gaussian_preserves_compact_iff
end
end APSS

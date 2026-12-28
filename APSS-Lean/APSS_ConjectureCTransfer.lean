import APSS_ConjectureBelowDiagonal
import APSS_SectionRankedCharacterization
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Gaussian section means characterize almost sure boundedness, without any
finite-dimensional comparison hypothesis. -/
theorem conjectureC_uniform_mean_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
        (∫ z, matrixOperator p q
          (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C := by
  refine ⟨sectionGaussian_necessary μ A g hg hind hlaw hp hqv,?_⟩
  rintro ⟨C,_,hC⟩
  filter_upwards [(sectionGaussian_sufficient μ A g hg hind hlaw hp hqv.lt.le hC).2] with ω hω
  exact (infiniteSectionNorm_finite_iff _ hp hqv.left_pos).mpr hω

/-- Abstract transfer of a positive two-sided finite Gaussian estimate to C. -/
theorem conjectureC_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (S : ℕ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ N, c * S N ≤
      (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ∧
      (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C * S N) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N, S N ≤ D := by
  rw [conjectureC_uniform_mean_iff μ A g hg hind hlaw hp hqv]
  constructor
  · rintro ⟨D,hD,hmean⟩
    exact ⟨D/c,div_nonneg hD hc.le,fun N => (le_div_iff₀ hc).mpr
      (by rw [mul_comm]; exact (h N).1.trans (hmean N))⟩
  · rintro ⟨D,hD,hbound⟩
    exact ⟨C*D,mul_nonneg hC hD,fun N => (h N).2.trans
      (mul_le_mul_of_nonneg_left (hbound N) hC)⟩

/-- The zero-one law upgrades failure of almost-sure boundedness to almost-sure divergence. -/
theorem conjectureC_failure_ae_infinite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => M ij.1 ij.2) μ)
    (hbad : ¬ ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => M i j ω) p q < ⊤) :
    μ {ω | infiniteSectionNorm (fun i j => M i j ω) p q = ⊤} = 1 := by
  rcases matrix_norm_zero_one μ M hp hqv hm hind with h | h
  · exfalso
    apply hbad
    rw [ae_iff]
    simpa only [not_lt,top_le_iff] using h
  · exact h

#print axioms conjectureC_uniform_mean_iff
#print axioms conjectureC_transfer
#print axioms conjectureC_failure_ae_infinite
end
end APSS

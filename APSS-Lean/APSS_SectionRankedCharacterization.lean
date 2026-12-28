import APSS_SectionSuperquadratic
import APSS_TheoremBWeakColumnLower

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Necessity of all three infinite conditions for 1<p≤q<2. -/
theorem sectionRanked_subquadratic_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ ∧
    infiniteRankedColumnValue A (2*q/(2-q)) < ⊤ := by
  have hq := hp.trans_le hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨h1,h2⟩ := sectionGaussian_necessary_square μ A g hg hind hlaw hp hq hfin
  refine ⟨h1,h2,?_⟩
  apply sectionGaussian_necessary_rank μ A g hg hind hlaw hp0 hqv (by positivity)
    (κ := gaussianMaxLowerConstant⁻¹) (inv_nonneg.mpr gaussianMaxLowerConstant_pos.le) hfin
  intro N
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ gaussianMaxLowerConstant_pos).mpr
    (by rw [mul_comm]; exact theoremB_L_lower (fun (i j : Fin N) => A i j) hp0 hq hq2)

/-- Necessity of all three conditions in the superquadratic regime. -/
theorem sectionRanked_superquadratic_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ ∧
    infiniteRankedColumnValue (fun j i => A i j) (2*p/(p-2)) < ⊤ := by
  let t := p/(p-1)
  let v := q/(q-1)
  have hp1 : 1 < p := by linarith
  have hq1 := hp1.trans_le hpq
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqv : q.HolderConjugate v := (Real.holderConjugate_iff_eq_conjExponent hq1).2 rfl
  have hvt : v ≤ t := by
    dsimp [v,t]
    apply (div_le_div_iff₀ (by linarith : 0 < q-1) (by linarith : 0 < p-1)).mpr
    nlinarith
  have ht2 : t < 2 := by
    dsimp [t]
    apply (div_lt_iff₀ (by linarith : 0 < p-1)).mpr
    linarith
  have hindT : iIndepFun (fun ij : ℕ×ℕ => g ij.2 ij.1) μ :=
    hind.precomp (Equiv.prodComm ℕ ℕ).injective
  have hfinT : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun j i => A i j*g i j ω) v t < ⊤ := by
    filter_upwards [hfin] with ω hω
    exact (sectionOperator_dual _ hpt hqv) ▸ hω
  obtain ⟨h2,h1,hL⟩ := sectionRanked_subquadratic_necessary μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) hindT (fun j i => hlaw i j) hqv.symm.lt hvt ht2 hfinT
  dsimp [v,t] at h1 h2 hL
  rw [theoremB_double_conjugate hp1,theoremB_double_conjugate hq1] at h1
  rw [theoremB_dual_weak_exponent hp] at hL
  exact ⟨h1,h2,hL⟩

/-- Exact almost-sure characterization for finite subquadratic exponents. -/
theorem sectionRanked_subquadratic_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ ∧
    infiniteRankedColumnValue A (2*q/(2-q)) < ⊤ := by
  refine ⟨sectionRanked_subquadratic_necessary μ A g hg hind hlaw hp hpq hq2,?_⟩
  rintro ⟨h1,h2,hL⟩
  filter_upwards [sectionRanked_subquadratic_sufficient μ A g hg hind hlaw hp hpq hq2 h1 h2 hL] with ω hω
  exact (infiniteSectionNorm_finite_iff _ (by linarith) (by linarith)).mpr hω

/-- Exact almost-sure characterization for finite superquadratic exponents. -/
theorem sectionRanked_superquadratic_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ ∧
    infiniteRankedColumnValue (fun j i => A i j) (2*p/(p-2)) < ⊤ := by
  refine ⟨sectionRanked_superquadratic_necessary μ A g hg hind hlaw hp hpq,?_⟩
  rintro ⟨h1,h2,hL⟩
  filter_upwards [sectionRanked_superquadratic_sufficient μ A g hg hind hlaw hp hpq h1 h2 hL] with ω hω
  exact (infiniteSectionNorm_finite_iff _ (by linarith) (by linarith)).mpr hω

#print axioms sectionRanked_subquadratic_necessary
#print axioms sectionRanked_superquadratic_necessary
#print axioms sectionRanked_subquadratic_iff
#print axioms sectionRanked_superquadratic_iff
end
end APSS

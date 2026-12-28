import APSS_SectionRankedNecessaryCriteria

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Infinite section norms obey duality, including the unbounded case. -/
theorem sectionOperator_dual (M : ℕ → ℕ → ℝ) {p q v t : ℝ}
    (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v) :
    infiniteSectionNorm M p q = infiniteSectionNorm (fun j i => M i j) v t := by
  unfold infiniteSectionNorm
  apply iSup_congr
  intro N
  exact congrArg ENNReal.ofReal (rankedBlock_operator_dual (fun (i j : Fin N) => M i j) hpt hqv)

/-- The sufficient direction of Theorem C in the superquadratic region,
through the certified subquadratic theorem and exact infinite duality. -/
theorem sectionRanked_superquadratic_sufficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q)
    (hD1 : infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤)
    (hD2 : infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤)
    (hL : infiniteRankedColumnValue (fun j i => A i j) (2*p/(p-2)) < ⊤) :
    ∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S := by
  let v := q/(q-1)
  let t := p/(p-1)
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
  have hDT : infiniteSectionNorm (fun i j => (A i j)^2) ((t/(t-1))/2) ((v/(v-1))/2) < ⊤ := by
    dsimp [t,v]
    rw [theoremB_double_conjugate hp1,theoremB_double_conjugate hq1]
    exact hD1
  have hLT : infiniteRankedColumnValue (fun j i => A i j) (2*t/(2-t)) < ⊤ := by
    dsimp [t]
    rwa [theoremB_dual_weak_exponent hp]
  have hindT : iIndepFun (fun ij : ℕ×ℕ => g ij.2 ij.1) μ :=
    hind.precomp (Equiv.prodComm ℕ ℕ).injective
  have H := sectionRanked_subquadratic_sufficient μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) hindT (fun j i => hlaw i j) hqv.symm.lt hvt ht2 hD2 hDT hLT
  filter_upwards [H] with ω hω
  apply (infiniteSectionNorm_finite_iff _ hpt.left_pos hqv.left_pos).mp
  rw [sectionOperator_dual _ hpt hqv]
  exact (infiniteSectionNorm_finite_iff _ hqv.symm.left_pos hpt.symm.left_pos).mpr hω

#print axioms sectionOperator_dual
#print axioms sectionRanked_superquadratic_sufficient
end
end APSS

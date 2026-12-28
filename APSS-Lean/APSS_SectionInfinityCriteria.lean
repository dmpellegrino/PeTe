import APSS_SectionInfinityNorms
import APSS_SectionQOneCriterion
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ)
variable (hg : ∀ i j, Measurable (g i j))
variable (hind : iIndepFun (fun ij : ℕ×ℕ=>g ij.1 ij.2) μ)
variable (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)

include hg hind hlaw

theorem theoremC_toInfinity_scale_iff {p : ℝ} (hp : 1 < p) :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j=>A i j*g i j ω) p < ⊤) ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ, 0 < N →
        theoremBInfinityOutputScale p (fun (i j : Fin N)=>A i j) ≤ S := by
  let t := p/(p-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have ht : 1 < t := hpt.symm.lt
  let B := fun i j=>A j i
  let h := fun (i j : ℕ) ω=>g j i ω
  have hh (i j : ℕ) : Measurable (h i j) := hg _ _
  have hindT : iIndepFun (fun ij : ℕ×ℕ=>h ij.1 ij.2) μ := hind.precomp (Equiv.prodComm ℕ ℕ).injective
  have hl (i j : ℕ) : μ.map (h i j) = gaussianReal 0 1 := hlaw _ _
  have hmiff : (∀ᵐ ω ∂μ,infiniteSectionNorm (fun i j=>B i j*h i j ω) 1 t < ⊤) ↔
      ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ,
        (∫ z,matrixOperator 1 t (gaussianMatrix (fun (i j : Fin N)=>B i j) z) ∂stdGaussianE (N*N)) ≤ D := by
    refine ⟨sectionGaussian_necessary μ B h hh hindT hl (by norm_num) hpt.symm,?_⟩
    rintro ⟨D,hD,H⟩
    filter_upwards [(sectionGaussian_sufficient μ B h hh hindT hl (by norm_num) ht.le H).2] with ω hw
    exact (infiniteSectionNorm_finite_iff _ (by norm_num) hpt.right_pos).mpr hw
  simp_rw [infiniteSectionNormToInfinity_dual _ hp]
  change (∀ᵐ ω ∂μ,infiniteSectionNorm (fun i j=>B i j*h i j ω) 1 t < ⊤) ↔ _
  rw [hmiff]
  obtain ⟨c,C,hc,hC,H⟩ := theoremB_infinityOutput hp
  have H' (N : ℕ) (hN : 0 < N) := H (Nat.mul_pos hN hN) (fun (i j : Fin N)=>A i j)
  constructor
  · rintro ⟨D,hD,hmean⟩
    refine ⟨D/c,div_nonneg hD hc.le,?_⟩
    intro N hN
    have hL := (H' N hN).1
    rw [matrixToInfinity_gaussian_dual hN _ hp] at hL
    exact (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hL.trans (hmean N))
  · rintro ⟨D,hD,hscale⟩
    refine ⟨C*D,mul_nonneg hC hD,?_⟩
    intro N
    by_cases hN : N=0
    · subst N
      have E (z : GSpace (0*0)) : matrixOperator 1 t (gaussianMatrix (fun (i j : Fin 0)=>B i j) z) = 0 := matrixOperator_zero_dim 1 t _ (by norm_num) hpt.right_pos
      simp_rw [E,integral_zero]
      positivity
    have hpN : 0 < N := Nat.pos_of_ne_zero hN
    have hU := (H' N hpN).2
    rw [matrixToInfinity_gaussian_dual hpN _ hp] at hU
    exact hU.trans (mul_le_mul_of_nonneg_left (hscale N hpN) hC)

theorem theoremC_fromInfinity_scale_iff {q : ℝ} (hq : 1 < q) :
    (∀ᵐ ω ∂μ, infiniteSectionNormFromInfinity (fun i j=>A i j*g i j ω) q < ⊤) ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ, 0 < N →
        theoremBInfinityInputScale q (fun (i j : Fin N)=>A i j) ≤ S := by
  have hqt : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  simp_rw [infiniteSectionNormFromInfinity_dual _ hq]
  rw [theoremC_qone_scale_iff μ (fun i j=>A j i) (fun i j=>g j i) (fun i j=>hg j i)
    (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun i j=>hlaw j i) hqt.symm.lt.le]
  simp only [sectionQOneScale,if_neg (ne_of_gt hqt.symm.lt),theoremBInfinityInputScale,
    theoremB_double_conjugate hq,add_comm]

theorem theoremC_infinityInfinity_scale_iff :
    (∀ᵐ ω ∂μ, infiniteSectionNormInfinityInfinity (fun i j=>A i j*g i j ω) < ⊤) ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ, 0 < N →
        theoremBPOneLowScale 1 (fun (i j : Fin N)=>A j i) ≤ S := by
  simp_rw [infiniteSectionNormInfinityInfinity_dual]
  simpa [sectionQOneScale] using
    theoremC_qone_scale_iff μ (fun i j=>A j i) (fun i j=>g j i) (fun i j=>hg j i)
      (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun i j=>hlaw j i) (p:=1) le_rfl

#print axioms theoremC_toInfinity_scale_iff
#print axioms theoremC_fromInfinity_scale_iff
#print axioms theoremC_infinityInfinity_scale_iff
end
end APSS

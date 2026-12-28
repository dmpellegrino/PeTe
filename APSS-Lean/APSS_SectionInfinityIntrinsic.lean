import APSS_SectionCPoneExact
import APSS_SectionCOneOne
import APSS_SectionCOneInfinity
import APSS_SectionQOneIntrinsic
import APSS_SectionInfinityOneCriterion
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 200000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ)
variable (hg : ∀ i j, Measurable (g i j))
variable (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
variable (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
include hg hind hlaw

/-- The genuine q=∞ superquadratic criterion, with the ranked row norms. -/
theorem theoremC_toInfinity_superquadratic_intrinsic_iff {p : ℝ} (hp : 2 < p) :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) p < ⊤) ↔
    infiniteSectionNormToInfinity (fun i j => (A i j)^2) (p/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) (1/2) ((p/(p-1))/2) < ⊤ ∧
    infiniteRankedColumnValue (fun j i => A i j) (2*p/(p-2)) < ⊤ := by
  have hp1 : 1 < p := by linarith
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have ht2 : p/(p-1) < 2 := (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  simp_rw [infiniteSectionNormToInfinity_dual _ hp1]
  rw [theoremC_pone_subquadratic_exact_iff μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun j i => hlaw i j)
    hpt.symm.lt ht2, theoremB_double_conjugate hp1,theoremB_dual_weak_exponent hp]
  tauto

/-- The crossing criterion at infinite output, including p=2. -/
theorem theoremC_toInfinity_crossing_intrinsic_iff {p : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) p < ⊤) ↔
    infiniteSectionNormToInfinity (fun i j => (A i j)^2) (p/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) (1/2) ((p/(p-1))/2) < ⊤ ∧
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  have ht2 : 2 ≤ p/(p-1) := (le_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  simp_rw [infiniteSectionNormToInfinity_dual _ hp]
  rw [theoremC_pone_crossing_exact_iff μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun j i => hlaw i j) ht2,
    theoremB_double_conjugate hp]
  have he (ω : Ω) : (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A j i*g j i ω|) =
      (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) := iSup_comm
  simp_rw [he]
  tauto

/-- The infinite-input finite-output case is below the diagonal; its
two square operators suffice with no extra rank criterion. -/
theorem theoremC_fromInfinity_intrinsic_iff {q : ℝ} (hq : 1 < q) :
    (∀ᵐ ω ∂μ, infiniteSectionNormFromInfinity (fun i j => A i j*g i j ω) q < ⊤) ↔
    infiniteSectionNormFromInfinity (fun i j => (A i j)^2) (q/2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) (1/2) < ⊤ := by
  have hqt : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  simp_rw [infiniteSectionNormFromInfinity_dual _ hq]
  rw [theoremC_qone_intrinsic_iff μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun j i => hlaw i j) hqt.symm.lt,
    theoremB_double_conjugate hq]
  exact ⟨fun ⟨h1,h2⟩ => ⟨h2,h1⟩,fun ⟨h1,h2⟩ => ⟨h2,h1⟩⟩

/-- Full ∞→∞ criterion: the rank now concerns the rows' ℓ₂ norms. -/
theorem theoremC_infinityInfinity_intrinsic_iff :
    (∀ᵐ ω ∂μ, infiniteSectionNormInfinityInfinity (fun i j => A i j*g i j ω) < ⊤) ↔
    infiniteSectionNormInfinityInfinity (fun i j => (A i j)^2) < ⊤ ∧
    infiniteSectionNorm (fun j i => (A i j)^2) (1/2) (1/2) < ⊤ ∧
    infiniteRankedColumnValue (fun j i => A i j) 2 < ⊤ := by
  simp_rw [infiniteSectionNormInfinityInfinity_dual]
  rw [theoremC_one_one_iff μ (fun j i => A i j) (fun j i => g i j)
    (fun j i => hg i j) (hind.precomp (Equiv.prodComm ℕ ℕ).injective) (fun j i => hlaw i j)]
  constructor
  · rintro ⟨hD,hL⟩
    have H := theoremC_one_one_D2 (fun j i => A i j) hL
    rw [infiniteSectionNormInfinityInfinity_dual] at H
    exact ⟨H,hD,hL⟩
  · rintro ⟨_,hD,hL⟩
    exact ⟨hD,hL⟩

/-- At 1→∞ the entry maximum controls both deterministic square norms;
the third criterion is the exact infinite expected Gaussian maximum. -/
theorem theoremC_oneInfinity_intrinsic_iff :
    (∀ᵐ ω ∂μ, infiniteSectionNormToInfinity (fun i j => A i j*g i j ω) 1 < ⊤) ↔
    infiniteSectionNormToInfinity (fun i j => (A i j)^2) (1/2) < ⊤ ∧
    infiniteSectionNormToInfinity (fun j i => (A i j)^2) (1/2) < ⊤ ∧
    (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤ := by
  rw [theoremC_oneInfinity_iff μ A g hg hind hlaw]
  constructor
  · intro H
    obtain ⟨C,hC,hmean⟩ := (theoremC_oneInfinity_mean_iff μ A g hg hind hlaw).mp
      ((theoremC_oneInfinity_iff μ A g hg hind hlaw).mpr H)
    let D := C/gaussianMomentFactor 1
    have hD : 0 ≤ D := div_nonneg hC sectionGaussian_absMean_pos.le
    have hb (N : ℕ) (i j : Fin N) : |A i j| ≤ D := by
      apply (le_div_iff₀ sectionGaussian_absMean_pos).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left
        (abs_le_absMaxOn Finset.univ (fun ij : Fin N×Fin N => A ij.1 ij.2) (Finset.mem_univ (i,j)))
        sectionGaussian_absMean_pos.le).trans
        ((theoremB_entry_deterministic_lower (fun (i j : Fin N) => A i j)).trans (hmean N))
    have hb2 (N : ℕ) (i j : Fin N) : |(A i j)^2| ≤ D^2 := by
      rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb N i j) 2
    refine ⟨?_,?_,H⟩ <;> apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := D^2)) <;> apply iSup_le <;> intro N
    · exact ENNReal.ofReal_le_ofReal (matrixToInfinity_small_bound _ (by norm_num) (by norm_num) (sq_nonneg D) (hb2 N))
    · exact ENNReal.ofReal_le_ofReal (matrixToInfinity_small_bound _ (by norm_num) (by norm_num) (sq_nonneg D) (fun j i => hb2 N i j))
  · exact fun ⟨_,_,H⟩ => H

/-- At ∞→1, each square map is from the cube into ℓ_{1/2};
the intrinsic criterion contains precisely those two deterministic norms. -/
theorem theoremC_infinityOne_intrinsic_iff :
    (∀ᵐ ω ∂μ, infiniteSectionNormFromInfinity (fun i j => A i j*g i j ω) 1 < ⊤) ↔
    infiniteSectionNormFromInfinity (fun i j => (A i j)^2) (1/2) < ⊤ ∧
    infiniteSectionNormFromInfinity (fun j i => (A i j)^2) (1/2) < ⊤ := by
  rw [theoremC_infinityOne_scale_iff μ A g hg hind hlaw]
  have hD1 (N : ℕ) : 0 ≤ matrixDualOne 1 (fun (i j : Fin N) => A j i) := matrixDualTest_nonneg _ _ _
  have hD2 (N : ℕ) : 0 ≤ matrixDualOne 1 (fun (i j : Fin N) => A i j) := matrixDualTest_nonneg _ _ _
  have hz (B : Fin 0 → Fin 0 → ℝ) : matrixDualOne 1 B = 0 := by simp [matrixDualOne,matrixDualTest]
  constructor
  · rintro ⟨C,hC,H⟩
    have H1 (N : ℕ) : matrixDualOne 1 (fun (i j : Fin N) => A j i) ≤ C := by
      by_cases hN : N=0
      · subst N; rw [hz]; exact hC
      · linarith [H N (Nat.pos_of_ne_zero hN),hD2 N]
    have H2 (N : ℕ) : matrixDualOne 1 (fun (i j : Fin N) => A i j) ≤ C := by
      by_cases hN : N=0
      · subst N; rw [hz]; exact hC
      · linarith [H N (Nat.pos_of_ne_zero hN),hD1 N]
    refine ⟨?_,?_⟩ <;> apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := C^2)) <;> apply iSup_le <;> intro N
    · rw [← qone_D2_square_eq_fromInfinity (fun (i j : Fin N) => A j i) (by norm_num : (0:ℝ)<1)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hD1 N) (H1 N) 2)
    · rw [← qone_D2_square_eq_fromInfinity (fun (i j : Fin N) => A i j) (by norm_num : (0:ℝ)<1)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hD2 N) (H2 N) 2)
  · rintro ⟨h1,h2⟩
    let D1 := Real.sqrt (infiniteSectionNormFromInfinity (fun i j => (A i j)^2) (1/2)).toReal
    let D2 := Real.sqrt (infiniteSectionNormFromInfinity (fun j i => (A i j)^2) (1/2)).toReal
    have H1 (N : ℕ) : matrixDualOne 1 (fun (i j : Fin N) => A j i) ≤ D1 := by
      apply (sq_le_sq₀ (hD1 N) (Real.sqrt_nonneg _)).mp
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D1)).mp
      rw [qone_D2_square_eq_fromInfinity _ (by norm_num : (0:ℝ)<1)]
      dsimp [D1]
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h1.ne]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (matrixFromInfinity (1/2) (fun (i j : Fin N) => (A i j)^2))) N
    have H2 (N : ℕ) : matrixDualOne 1 (fun (i j : Fin N) => A i j) ≤ D2 := by
      apply (sq_le_sq₀ (hD2 N) (Real.sqrt_nonneg _)).mp
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D2)).mp
      rw [qone_D2_square_eq_fromInfinity _ (by norm_num : (0:ℝ)<1)]
      dsimp [D2]
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h2.ne]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (matrixFromInfinity (1/2) (fun (j i : Fin N) => (A i j)^2))) N
    exact ⟨D1+D2,add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),fun N _ => add_le_add (H1 N) (H2 N)⟩

#print axioms theoremC_toInfinity_superquadratic_intrinsic_iff
#print axioms theoremC_toInfinity_crossing_intrinsic_iff
#print axioms theoremC_fromInfinity_intrinsic_iff
#print axioms theoremC_infinityInfinity_intrinsic_iff
#print axioms theoremC_oneInfinity_intrinsic_iff
#print axioms theoremC_infinityOne_intrinsic_iff
end
end APSS

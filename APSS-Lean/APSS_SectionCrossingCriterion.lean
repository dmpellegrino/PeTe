import APSS_SectionCrossingNecessary
import APSS_TheoremBCrossingInterior
import APSS_SectionZeroOne

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The finite maximum of moduli in the extended-norm convention is
precisely the real entry maximum used in Theorem B, including N=0. -/
theorem sectionEntrySup_eq_entryMax (M : ℕ → ℕ → ℝ) (N : ℕ) :
    sectionEntrySup M N = ENNReal.ofReal (theoremBEntryMax (fun (i j : Fin N) => M i j)) := by
  let b := theoremBEntryMax (fun (i j : Fin N) => M i j)
  have H : sectionEntrySup M N ≤ ENNReal.ofReal b := by
    apply iSup_le
    intro i
    apply iSup_le
    intro j
    exact ENNReal.ofReal_le_ofReal (abs_le_absMaxOn Finset.univ
      (fun ij : Fin N × Fin N => M ij.1 ij.2) (Finset.mem_univ (i,j)))
  have hfin : sectionEntrySup M N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
  apply le_antisymm H
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  apply absMaxOn_le _ _ ENNReal.toReal_nonneg
  intro ij _
  apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
  rw [ENNReal.ofReal_toReal hfin]
  exact le_iSup_of_le ij.1 (le_iSup_of_le ij.2 le_rfl)

/-- Exact expectation identity for the maxima of Gaussian square sections. -/
theorem sectionGaussian_entryMean_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) (N : ℕ) :
    (∫⁻ ω, sectionEntrySup (fun i j => A i j*g i j ω) N ∂μ) =
      ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin N) => A i j)) := by
  let F : Ω → GSpace (N*N) := fun ω =>
    (EuclideanSpace.equiv (Fin (N*N)) ℝ).symm
      (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
  have H := sectionGaussian_law μ g hg hind hlaw N
  change Measurable F ∧ μ.map F = stdGaussianE (N*N) at H
  let B : Fin N → Fin N → ℝ := fun i j => A i j
  let f := fun z => theoremBEntryMax (gaussianMatrix B z)
  have hfi : Integrable f (stdGaussianE (N*N)) := theoremB_entryMax_integrable B
  have hfm : Measurable f := measurable_absMaxOn Finset.univ
    (fun ij : Fin N × Fin N => fun z => gaussianMatrix B z ij.1 ij.2)
    (fun ij => by unfold gaussianMatrix; fun_prop)
  change _ = ENNReal.ofReal (∫ z, f z ∂stdGaussianE (N*N))
  rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun z => absMaxOn_nonneg _ _)),
    ← H.2, lintegral_map hfm.ennreal_ofReal H.1]
  apply lintegral_congr
  intro ω
  rw [sectionEntrySup_eq_entryMax]
  congr 2
  funext i j
  have E : finProdFinEquiv.symm (finProdFinEquiv (i,j)) = (i,j) :=
    Equiv.symm_apply_apply _ _
  change A i j*g i j ω =
    A i j*g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.val
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2.val ω
  rw [E]

/-- Exact infinite mean as the supremum of finite standard-Gaussian entry means. -/
theorem sectionGaussian_entryMean_iSup {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (⨆ N : ℕ, ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin N) => A i j))) =
      ∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ := by
  rw [← sectionEntrySup_lintegral μ (fun i j ω => A i j*g i j ω) (fun i j => measurable_const.mul (hg i j))]
  simp_rw [sectionGaussian_entryMean_eq μ A g hg hind hlaw]

/-- The three intrinsic crossing conditions from Theorem C. -/
def sectionCrossingCriteria {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ) (p q : ℝ) : Prop :=
  infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
  infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ ∧
  (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ) < ⊤

/-- The deterministic and probabilistic intrinsic conditions in crossing
are equivalent to the uniform section-scale criterion, with no LS assumption. -/
theorem sectionCrossing_criteria_iff_scale {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    sectionCrossingCriteria μ A g p q ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
        theoremBCrossingScale p q (fun (i j : Fin N) => A i j) ≤ C := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  constructor
  · rintro ⟨hD1,hD2,hL⟩
    let D₁ := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2)).toReal
    let D₂ := Real.sqrt (infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2)).toReal
    let L := (∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j*g i j ω|) ∂μ).toReal
    have HD1 (N : ℕ) : gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) ≤ D₁ := by
      apply sectionSquare_bound hp0 hq0 A (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD1.ne]
    have HD2 (N : ℕ) : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun (j i : Fin N) => A i j) ≤ D₂ := by
      apply sectionSquare_bound hqv.symm.left_pos hpt.symm.left_pos (fun j i => A i j) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD2.ne]
    have HL (N : ℕ) : theoremBEntryMean (fun (i j : Fin N) => A i j) ≤ L := by
      apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal hL.ne, ← sectionGaussian_entryMean_iSup μ A g hg hind hlaw]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (theoremBEntryMean (fun (i j : Fin N) => A i j))) N
    exact ⟨D₁+D₂+L, add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ENNReal.toReal_nonneg,
      fun N => add_le_add (add_le_add (HD1 N) (HD2 N)) (HL N)⟩
  · rintro ⟨C,hC,hScale⟩
    have hd1 (N : ℕ) : 0 ≤ gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) :=
      gridSquareFunctionSup_nonneg _ hp0 hq0
    have hd2 (N : ℕ) : 0 ≤ gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun (j i : Fin N) => A i j) :=
      gridSquareFunctionSup_nonneg _ hqv.symm.left_pos hpt.symm.left_pos
    have hl (N : ℕ) : 0 ≤ theoremBEntryMean (fun (i j : Fin N) => A i j) :=
      integral_nonneg (fun z => absMaxOn_nonneg _ _)
    have hScale' (N : ℕ) := hScale N
    simp only [theoremBCrossingScale] at hScale'
    refine ⟨sectionSquare_finite_of_bound A hp0 hq0 hC (fun N => by linarith [hScale' N,hd2 N,hl N]),
      sectionSquare_finite_of_bound (fun j i => A i j) hqv.symm.left_pos hpt.symm.left_pos hC
        (fun N => by linarith [hScale' N,hd1 N,hl N]), ?_⟩
    rw [← sectionGaussian_entryMean_iSup μ A g hg hind hlaw]
    exact (iSup_le fun N => ENNReal.ofReal_le_ofReal (by linarith [hScale' N,hd1 N,hd2 N])).trans_lt ENNReal.ofReal_lt_top

/-- Necessity in crossing is proved without LS. -/
theorem sectionCrossing_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) :
    sectionCrossingCriteria μ A g p q := by
  obtain ⟨hD1,hD2⟩ := sectionGaussian_necessary_square μ A g hg hind hlaw hp hq hfin
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  exact ⟨hD1,hD2,sectionGaussian_necessary_entry μ A g hg hind hlaw (by linarith) hqv hfin⟩

/-- Sufficiency in crossing conditional on the exact missing LS upper estimate. -/
theorem sectionCrossing_sufficient_of_LS {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (hLS : LSFiniteCrossingUpper p q) (hCrit : sectionCrossingCriteria μ A g p q) :
    ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤ := by
  have hq : 1 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨D,hD,H⟩ := (sectionCrossing_criteria_iff_scale μ A g hg hind hlaw hp hq).mp hCrit
  obtain ⟨C,hC,HU⟩ := (theoremB_crossing_upper_iff_LS hp hp2 hq2).mp hLS
  have hmean (N : ℕ) : (∫ z, matrixOperator p q
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C*D := by
    by_cases hN : N = 0
    · subst N
      have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
        funext i; exact Fin.elim0 i
      simp_rw [E,matrixOperator_zero hp0 hqv,integral_zero]
      positivity
    · exact (HU N N (Nat.pos_of_ne_zero hN) (Nat.pos_of_ne_zero hN) _).trans (mul_le_mul_of_nonneg_left (H N) hC)
  filter_upwards [(sectionGaussian_sufficient μ A g hg hind hlaw hp0 hq.le hmean).2] with ω hω
  exact (infiniteSectionNorm_finite_iff _ hp0 hq0).mpr hω

theorem theoremC_crossing_iff_of_LS {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (hq2 : 2 ≤ q)
    (hLS : LSFiniteCrossingUpper p q) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
      sectionCrossingCriteria μ A g p q :=
  ⟨sectionCrossing_necessary μ A g hg hind hlaw hp (by linarith),
    sectionCrossing_sufficient_of_LS μ A g hg hind hlaw hp hp2 hq2 hLS⟩

#print axioms sectionEntrySup_eq_entryMax
#print axioms sectionGaussian_entryMean_eq
#print axioms sectionGaussian_entryMean_iSup
#print axioms sectionCrossing_criteria_iff_scale
#print axioms sectionCrossing_necessary
#print axioms sectionCrossing_sufficient_of_LS
#print axioms theoremC_crossing_iff_of_LS
end
end APSS

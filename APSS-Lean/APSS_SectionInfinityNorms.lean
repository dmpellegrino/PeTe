import APSS_TheoremBInfinityCorners
import APSS_SectionEntrySup

open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 800000

def infiniteSectionNormToInfinity (M : ℕ → ℕ → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (matrixToInfinity p (fun (i j : Fin N)=>M i j))

def infiniteSectionNormFromInfinity (M : ℕ → ℕ → ℝ) (q : ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (matrixFromInfinity q (fun (i j : Fin N)=>M i j))

def infiniteSectionNormInfinityInfinity (M : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ N : ℕ, ENNReal.ofReal (matrixInfinityToInfinity (fun (i j : Fin N)=>M i j))

theorem matrixToInfinity_zero_dim (p : ℝ) (M : Fin 0 → Fin 0 → ℝ) (hp : 0 < p) :
    matrixToInfinity p M = 0 := by
  letI : Nonempty (MatrixTestBall 0 p) := ⟨matrixTestZero 0 p hp⟩
  unfold matrixToInfinity
  simp [absMaxOn,Finset.univ_eq_empty]

theorem matrixInfinityToInfinity_zero_dim (M : Fin 0 → Fin 0 → ℝ) :
    matrixInfinityToInfinity M = 0 := by
  letI : Nonempty (MatrixCube 0) := ⟨matrixCubeZero 0⟩
  unfold matrixInfinityToInfinity
  simp [absMaxOn,Finset.univ_eq_empty]

theorem matrixOperator_zero_dim (p q : ℝ) (M : Fin 0 → Fin 0 → ℝ) (hp : 0 < p) (hq : 0 < q) :
    matrixOperator p q M = 0 := by
  letI : Nonempty (MatrixTestBall 0 p) := ⟨matrixTestZero 0 p hp⟩
  simp [matrixOperator,matrixPowerSup,Real.zero_rpow (inv_ne_zero hq.ne')]

theorem sectionOperator_toInfinity_dual (M : ℕ → ℕ → ℝ) {p : ℝ} (hp : 1 < p) (N : ℕ) :
    matrixToInfinity p (fun (i j : Fin N)=>M i j) =
    matrixOperator 1 (p/(p-1)) (fun (i j : Fin N)=>M j i) := by
  by_cases hN : N=0
  · subst N
    rw [matrixToInfinity_zero_dim _ _ (by linarith),matrixOperator_zero_dim _ _ _ (by norm_num) (by positivity)]
  · exact matrixToInfinity_dual (Nat.pos_of_ne_zero hN) _ hp

theorem sectionOperator_infinityInfinity_dual (M : ℕ → ℕ → ℝ) (N : ℕ) :
    matrixInfinityToInfinity (fun (i j : Fin N)=>M i j) =
    matrixOperator 1 1 (fun (i j : Fin N)=>M j i) := by
  by_cases hN : N=0
  · subst N
    rw [matrixInfinityToInfinity_zero_dim,matrixOperator_zero_dim _ _ _ (by norm_num) (by norm_num)]
  · exact matrixInfinityToInfinity_dual (Nat.pos_of_ne_zero hN) _

theorem infiniteSectionNormToInfinity_dual (M : ℕ → ℕ → ℝ) {p : ℝ} (hp : 1 < p) :
    infiniteSectionNormToInfinity M p = infiniteSectionNorm (fun i j=>M j i) 1 (p/(p-1)) := by
  unfold infiniteSectionNormToInfinity infiniteSectionNorm
  simp_rw [sectionOperator_toInfinity_dual M hp]

theorem infiniteSectionNormFromInfinity_dual (M : ℕ → ℕ → ℝ) {q : ℝ} (hq : 1 < q) :
    infiniteSectionNormFromInfinity M q = infiniteSectionNorm (fun i j=>M j i) (q/(q-1)) 1 := by
  unfold infiniteSectionNormFromInfinity infiniteSectionNorm
  simp_rw [matrixFromInfinity_dual _ hq]

theorem infiniteSectionNormInfinityInfinity_dual (M : ℕ → ℕ → ℝ) :
    infiniteSectionNormInfinityInfinity M = infiniteSectionNorm (fun i j=>M j i) 1 1 := by
  unfold infiniteSectionNormInfinityInfinity infiniteSectionNorm
  simp_rw [sectionOperator_infinityInfinity_dual M]

theorem matrixFromInfinity_one_eq {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    matrixFromInfinity 1 A = matrixCubeOperator A := by
  simp only [matrixFromInfinity,matrixCubeOperator,matrixTotalTest,matrixRowPower,Real.rpow_one,one_div,inv_one]

theorem sectionEntrySup_eq_entryMax_infty (M : ℕ → ℕ → ℝ) (N : ℕ) :
    sectionEntrySup M N = ENNReal.ofReal (theoremBEntryMax (fun (i j : Fin N)=>M i j)) := by
  unfold sectionEntrySup theoremBEntryMax
  apply le_antisymm
  · exact iSup_le fun i=>iSup_le fun j=>ENNReal.ofReal_le_ofReal (abs_le_absMaxOn Finset.univ
      (fun ij : Fin N × Fin N=>M ij.1 ij.2) (Finset.mem_univ (i,j)))
  · by_cases hN : N=0
    · subst N; simp [absMaxOn,Finset.univ_eq_empty]
    · letI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
      obtain ⟨ij,_,hEq⟩ := absMaxOn_attained Finset.univ Finset.univ_nonempty
        (fun ij : Fin N × Fin N=>M ij.1 ij.2)
      rw [hEq]
      exact le_iSup_of_le ij.1 (le_iSup_of_le ij.2 le_rfl)

theorem infiniteSectionNormOneToInfinity (M : ℕ → ℕ → ℝ) :
    infiniteSectionNormToInfinity M 1 = ⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |M i j| := by
  unfold infiniteSectionNormToInfinity
  simp_rw [matrixOneToInfinity_eq,←sectionEntrySup_eq_entryMax_infty]
  exact sectionEntrySup_eq M

theorem sectionOperator_toInfinity_monotone (M : ℕ → ℕ → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Monotone (fun N : ℕ=>matrixToInfinity p (fun (i j : Fin N)=>M i j)) := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    intro N K hNK
    simp_rw [matrixOneToInfinity_eq]
    have H : ENNReal.ofReal (theoremBEntryMax (fun (i j : Fin N)=>M i j)) ≤
        ENNReal.ofReal (theoremBEntryMax (fun (i j : Fin K)=>M i j)) := by
      rw [←sectionEntrySup_eq_entryMax_infty M N,←sectionEntrySup_eq_entryMax_infty M K]
      exact sectionEntrySup_mono M hNK
    exact (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ theoremBEntryMax (fun (i j : Fin K)=>M i j) from absMaxOn_nonneg _ _)).mp H
  · simp_rw [sectionOperator_toInfinity_dual M h]
    exact sectionOperator_monotone (fun i j=>M j i) (p:=1) (q:=p/(p-1)) (by norm_num) (by positivity)

theorem sectionCubeOperator_monotone (M : ℕ → ℕ → ℝ) :
    Monotone (fun N : ℕ=>matrixCubeOperator (fun (i j : Fin N)=>M i j)) := by
  intro N K hNK
  letI : Nonempty (MatrixCube N) := ⟨matrixCubeZero N⟩
  unfold matrixCubeOperator
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let y : MatrixCube K := ⟨fun j=>sectionExtension x.val j,by
    intro j
    by_cases hj : j.val<N
    · simpa [sectionExtension,hj] using x.property ⟨j.val,hj⟩
    · simp [sectionExtension,hj]⟩
  have H := le_csSup (matrixCubeOperator_bdd (fun (i j : Fin K)=>M i j)) (Set.mem_range_self y)
  simp only [matrixTotalTest,matrixRowPower,Real.rpow_one] at H ⊢
  have he (i : Fin K) : (∑ j : Fin K,M i j*y.val j) = ∑ j : Fin N,M i j*x.val j :=
    sectionExtension_row_sum hNK M x.val i
  simp_rw [he] at H
  rw [Fin.sum_univ_eq_sum_range (fun i=>|∑ j : Fin N,M i j*x.val j|)] at H
  rw [Fin.sum_univ_eq_sum_range (fun i=>|∑ j : Fin N,M i j*x.val j|)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNK) (fun _ _ _=>abs_nonneg _)).trans H

theorem sectionOperator_fromInfinity_monotone (M : ℕ → ℕ → ℝ) {q : ℝ} (hq : 1 ≤ q) :
    Monotone (fun N : ℕ=>matrixFromInfinity q (fun (i j : Fin N)=>M i j)) := by
  rcases eq_or_lt_of_le hq with h|h
  · subst q
    simp_rw [matrixFromInfinity_one_eq]
    exact sectionCubeOperator_monotone M
  · simp_rw [matrixFromInfinity_dual _ h]
    exact sectionOperator_monotone (fun i j=>M j i) (p:=q/(q-1)) (q:=1) (by positivity) (by norm_num)

theorem sectionOperator_infinityInfinity_monotone (M : ℕ → ℕ → ℝ) :
    Monotone (fun N : ℕ=>matrixInfinityToInfinity (fun (i j : Fin N)=>M i j)) := by
  simp_rw [sectionOperator_infinityInfinity_dual M]
  exact sectionOperator_monotone (fun i j=>M j i) (p:=1) (q:=1) (by norm_num) (by norm_num)

theorem infiniteSectionNormToInfinity_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ → ℕ → Ω → ℝ) (hm : ∀ i j, Measurable (M i j)) {p : ℝ} (hp : 1 ≤ p) :
    Measurable (fun ω=>infiniteSectionNormToInfinity (fun i j=>M i j ω) p) := by
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    simp_rw [infiniteSectionNormOneToInfinity]
    exact Measurable.iSup fun i=>Measurable.iSup fun j=>(continuous_abs.measurable.comp (hm i j)).ennreal_ofReal
  · simp_rw [infiniteSectionNormToInfinity_dual _ h]
    exact infiniteSectionNorm_measurable _ (by norm_num) (by positivity) (fun i j=>hm j i)

theorem infiniteSectionNormFromInfinity_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ → ℕ → Ω → ℝ) (hm : ∀ i j, Measurable (M i j)) {q : ℝ} (hq : 1 ≤ q) :
    Measurable (fun ω=>infiniteSectionNormFromInfinity (fun i j=>M i j ω) q) := by
  rcases eq_or_lt_of_le hq with h|h
  · subst q
    unfold infiniteSectionNormFromInfinity
    simp_rw [matrixFromInfinity_one_eq]
    exact Measurable.iSup fun n=>(matrixCubeOperator_measurable (fun (i j : Fin n)=>M i j) (fun i j=>hm i j)).ennreal_ofReal
  · simp_rw [infiniteSectionNormFromInfinity_dual _ h]
    exact infiniteSectionNorm_measurable _ (by positivity) (by norm_num) (fun i j=>hm j i)

theorem infiniteSectionNormInfinityInfinity_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ → ℕ → Ω → ℝ) (hm : ∀ i j, Measurable (M i j)) :
    Measurable (fun ω=>infiniteSectionNormInfinityInfinity (fun i j=>M i j ω)) := by
  simp_rw [infiniteSectionNormInfinityInfinity_dual]
  exact infiniteSectionNorm_measurable _ (by norm_num) (by norm_num) (fun i j=>hm j i)

#print axioms matrixToInfinity_zero_dim
#print axioms matrixInfinityToInfinity_zero_dim
#print axioms matrixOperator_zero_dim
#print axioms sectionOperator_toInfinity_dual
#print axioms sectionOperator_infinityInfinity_dual
#print axioms infiniteSectionNormToInfinity_dual
#print axioms infiniteSectionNormFromInfinity_dual
#print axioms infiniteSectionNormInfinityInfinity_dual
#print axioms matrixFromInfinity_one_eq
#print axioms sectionEntrySup_eq_entryMax_infty
#print axioms infiniteSectionNormOneToInfinity
#print axioms sectionOperator_toInfinity_monotone
#print axioms sectionCubeOperator_monotone
#print axioms sectionOperator_fromInfinity_monotone
#print axioms sectionOperator_infinityInfinity_monotone
#print axioms infiniteSectionNormToInfinity_measurable
#print axioms infiniteSectionNormFromInfinity_measurable
#print axioms infiniteSectionNormInfinityInfinity_measurable
end
end APSS

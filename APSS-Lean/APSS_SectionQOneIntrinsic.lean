import APSS_SectionQOneCriterion
import APSS_SectionQOneZeroOne
import APSS_TheoremBInfinityInput
import APSS_SectionRankedNecessaryCriteria

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- A positive squared matrix is maximized over a cube at the all-ones vector. -/
theorem qone_D2_square_eq_fromInfinity {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) :
    (matrixDualOne s A)^2 = matrixFromInfinity (s/2) (fun j i => (A i j)^2) := by
  let D := (∑ j : Fin n, (∑ i : Fin m, (A i j)^2)^(s/2))^(1/(s/2))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have h1 : (matrixDualOne s A)^2 = D := by
    unfold matrixDualOne matrixDualTest
    simp only [one_mul]
    rw [← Real.rpow_two,← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [h1]
  letI : Nonempty (MatrixCube m) := ⟨matrixCubeZero m⟩
  let f : MatrixCube m → ℝ := fun x => (∑ j : Fin n, |∑ i, (A i j)^2*x.val i|^(s/2))^(1/(s/2))
  have H (x : MatrixCube m) : f x ≤ D := by
    dsimp [f,D]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply Finset.sum_le_sum
    intro j _
    apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (x.property i)
  change D = sSup (Set.range f)
  apply le_antisymm
  · let x : MatrixCube m := ⟨fun _ => 1, fun _ => by norm_num⟩
    have E : f x = D := by
      dsimp [f,D,x]
      simp only [mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_of_nonneg (by positivity)]
    exact E.symm.le.trans (le_csSup ⟨D,Set.forall_mem_range.mpr H⟩ (Set.mem_range_self x))
  · exact csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr H)

/-- The two squared-matrix norms exactly characterize the q=1 criterion when
p>1. The second is the section norm of the transpose from the cube. -/
theorem theoremC_qone_intrinsic_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p : ℝ} (hp : 1 < p) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p 1 < ⊤) ↔
    infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (1/2) < ⊤ ∧
    (⨆ N : ℕ, ENNReal.ofReal (matrixFromInfinity ((p/(p-1))/2)
      (fun (j i : Fin N) => (A i j)^2))) < ⊤ := by
  have hp0 : 0 < p := by linarith
  have ht : 0 < p/(p-1) := by positivity
  have hD1 (N : ℕ) : 0 ≤ matrixDOne p 1 (fun (i j : Fin N) => A i j) := matrixDOne_nonneg hp0 (by norm_num) _
  have hD2 (N : ℕ) : 0 ≤ matrixDualOne (p/(p-1)) (fun (i j : Fin N) => A i j) :=
    matrixDualTest_nonneg _ _ _
  have hD20 : matrixDualOne (p/(p-1)) (fun (i j : Fin 0) => A i j) = 0 := by
    simp [matrixDualOne,matrixDualTest,Real.zero_rpow (div_ne_zero (by linarith : p-1 ≠ 0) hp0.ne')]
  have hD10 : matrixDOne p 1 (fun (i j : Fin 0) => A i j) = 0 := by
    rw [pitt_DOne_grid_eq]
    letI : Nonempty (MatrixTestBall 0 p) := ⟨matrixTestZero 0 p hp0⟩
    simp [gridSquareFunctionSup]
  rw [theoremC_qone_scale_iff μ A g hg hind hlaw hp.le]
  simp_rw [sectionQOneScale,if_neg hp.ne']
  constructor
  · rintro ⟨D,hD,H⟩
    have HD1 (N : ℕ) : matrixDOne p 1 (fun (i j : Fin N) => A i j) ≤ D := by
      by_cases hn : N=0
      · subst N; simpa [hD10] using hD
      · linarith [H N (Nat.pos_of_ne_zero hn),hD2 N]
    have HD2 (N : ℕ) : matrixDualOne (p/(p-1)) (fun (i j : Fin N) => A i j) ≤ D := by
      by_cases hn : N=0
      · subst N; simpa [hD20] using hD
      · linarith [H N (Nat.pos_of_ne_zero hn),hD1 N]
    refine ⟨sectionSquare_finite_of_bound A hp0 (by norm_num) hD (fun N => by rw [←pitt_DOne_grid_eq]; exact HD1 N),?_⟩
    apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := D^2))
    apply iSup_le
    intro N
    rw [← qone_D2_square_eq_fromInfinity (fun (i j : Fin N) => A i j) ht]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hD2 N) (HD2 N) 2)
  · rintro ⟨h1,h2⟩
    let D1 := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (1/2)).toReal
    let D2 := Real.sqrt (⨆ N : ℕ, ENNReal.ofReal (matrixFromInfinity ((p/(p-1))/2)
      (fun (j i : Fin N) => (A i j)^2))).toReal
    have HD1 (N : ℕ) : matrixDOne p 1 (fun (i j : Fin N) => A i j) ≤ D1 := by
      rw [pitt_DOne_grid_eq]
      apply sectionSquare_bound hp0 (by norm_num) A (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h1.ne]
    have HD2 (N : ℕ) : matrixDualOne (p/(p-1)) (fun (i j : Fin N) => A i j) ≤ D2 := by
      apply (sq_le_sq₀ (hD2 N) (Real.sqrt_nonneg _)).mp
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg D2)).mp
      rw [qone_D2_square_eq_fromInfinity _ ht]
      dsimp [D2]
      rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h2.ne]
      exact le_iSup (fun N : ℕ => ENNReal.ofReal (matrixFromInfinity ((p/(p-1))/2)
        (fun (j i : Fin N) => (A i j)^2))) N
    exact ⟨D1+D2,add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),fun N _ => add_le_add (HD1 N) (HD2 N)⟩

/-- Failure of the exact finite-scale criterion forces probability-one divergence. -/
theorem theoremC_qone_failure_probability_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p : ℝ} (hp : 1 ≤ p)
    (hbad : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
        sectionQOneScale p (fun (i j : Fin N) => A i j) ≤ C) :
    μ {ω | infiniteSectionNorm (fun i j => A i j*g i j ω) p 1 = ⊤} = 1 := by
  have hI : iIndepFun (fun ij : ℕ×ℕ => fun ω => A ij.1 ij.2*g ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun _ => measurable_const.mul measurable_id)
  rcases qone_matrix_norm_zero_one μ (fun i j ω => A i j*g i j ω) (by linarith : 0 < p)
    (fun i j => measurable_const.mul (hg i j)) hI with h | h
  · exfalso
    apply hbad
    apply (theoremC_qone_scale_iff μ A g hg hind hlaw hp).mp
    rw [ae_iff]
    simpa only [not_lt,top_le_iff] using h
  · exact h

#print axioms qone_D2_square_eq_fromInfinity
#print axioms theoremC_qone_intrinsic_iff
#print axioms theoremC_qone_failure_probability_one
end
end APSS

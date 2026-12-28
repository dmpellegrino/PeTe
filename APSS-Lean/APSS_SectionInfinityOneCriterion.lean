import APSS_SectionInfinityCriteria
import APSS_EndpointGaussianCriterion
open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 600000

theorem cube_massBilinear_le {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : MatrixCube n) (y : MatrixCube m) :
    |massBilinear A x.val y.val| ≤ matrixCubeOperator A := by
  have H : massBilinear A x.val y.val = ∑ i,(∑ j,A i j*x.val j)*y.val i := by
    unfold massBilinear; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_mul _ _ _).symm
  rw [H]
  calc
    _ ≤ ∑ i,|(∑ j,A i j*x.val j)*y.val i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,|∑ j,A i j*x.val j| := Finset.sum_le_sum fun i _=>by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (y.property i)
    _ ≤ _ := by
      have HH := le_csSup (matrixCubeOperator_bdd A) (Set.mem_range_self x)
      simpa only [matrixCubeOperator,matrixTotalTest,matrixRowPower,Real.rpow_one] using HH

theorem cube_operator_le_of_bilinear {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {C : ℝ} (H : ∀ (x : MatrixCube n) (y : MatrixCube m), |massBilinear A x.val y.val| ≤ C) :
    matrixCubeOperator A ≤ C := by
  letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
  unfold matrixCubeOperator
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := rectangleDualBall_attains (b:=1) le_rfl (fun i=>∑ j,A i j*x.val j)
  let Y : MatrixCube m := ⟨y.val,by simpa using y.property⟩
  have he : massBilinear A x.val Y.val = ∑ i,(∑ j,A i j*x.val j)*y.val i := by
    unfold massBilinear; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_mul _ _ _).symm
  have HH := H x Y
  rw [he,hy] at HH
  simp only [Real.rpow_one,one_div,inv_one] at HH
  rw [abs_of_nonneg (show 0 ≤ ∑ i, |∑ j, A i j * x.val j| from Finset.sum_nonneg fun i _=>abs_nonneg _)] at HH
  simpa only [matrixTotalTest,matrixRowPower,Real.rpow_one] using HH

theorem cube_gaussian_mean_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (M : ℝ) (hM : 0 < M)
    (hm : (∫ z,matrixCubeOperator (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ M) :
    LipschitzWith ⟨M/gaussianMomentFactor 1,by positivity [gaussianMomentFactor_one_pos]⟩
      (fun z=>matrixCubeOperator (gaussianMatrix A z)) := by
  let μ := stdGaussianE (m*n)
  let e := fun (ij : Fin m×Fin n) (z : GSpace (m*n))=>z (finProdFinEquiv ij)
  have hind := (stdGaussianE_coord_independent (m*n)).precomp
    (finProdFinEquiv.injective : Function.Injective (finProdFinEquiv : Fin m×Fin n ≃ Fin (m*n)))
  have hg (ij : Fin m×Fin n) : μ.map (e ij) = gaussianReal 0 1 := stdGaussianE_coord_law _ _
  have hi := gaussian_weighted_power_integrable hind hg (fun ij=>A ij.1 ij.2) (p:=1) (by norm_num)
  have H := gaussian_weighted_power_integral hind hg (fun ij=>A ij.1 ij.2) 1 (by norm_num)
  simp only [Real.rpow_one] at hi H
  let x0 : MatrixCube n := ⟨fun _=>1,by simp⟩
  let y0 : MatrixCube m := ⟨fun _=>1,by simp⟩
  have hdom (z : GSpace (m*n)) : |∑ ij,A ij.1 ij.2*e ij z| ≤ matrixCubeOperator (gaussianMatrix A z) := by
    have HH := gaussianBilinear_eq A z x0.val y0.val
    dsimp [x0,y0] at HH
    simp only [mul_one] at HH
    change |∑ ij,A ij.1 ij.2*z (finProdFinEquiv ij)| ≤ _
    rw [HH]
    exact cube_massBilinear_le _ x0 y0
  have hmean := integral_mono hi ((theoremB_cube_gaussian_memLp A).integrable (by norm_num)) hdom
  have H' : (∫ z,|∑ ij,A ij.1 ij.2*e ij z| ∂μ) =
      Real.sqrt (∑ ij : Fin m×Fin n,(A ij.1 ij.2)^2)*gaussianMomentFactor 1 := by
    simpa [gaussianMomentFactor] using H
  rw [H'] at hmean
  have hE : (∑ i,∑ j,(A i j)^2) ≤ (M/gaussianMomentFactor 1)^2 := by
    have h := (le_div_iff₀ gaussianMomentFactor_one_pos).mpr (hmean.trans hm)
    rw [Fintype.sum_prod_type] at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (by positivity)] at hh
  let P := MatrixCube n × MatrixCube m
  letI : Nonempty P := ⟨matrixCubeZero n,matrixCubeZero m⟩
  let x : P → Fin n → ℝ := fun u=>u.1.val
  let y : P → Fin m → ℝ := fun u=>u.2.val
  let σ : ℝ≥0 := ⟨M/gaussianMomentFactor 1,by positivity [gaussianMomentFactor_one_pos]⟩
  let f := gaussianTruncatedSup A x y
  have henergy (u : P) : (∑ i,∑ j,(A i j)^2*(x u j)^2*(y u i)^2) ≤ (σ:ℝ)^2 := by
    refine le_trans ?_ hE
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have Hx := pow_le_pow_left₀ (abs_nonneg _) (u.1.property j) 2
    have Hy := pow_le_pow_left₀ (abs_nonneg _) (u.2.property i) 2
    simp only [sq_abs,one_pow] at Hx Hy
    exact (mul_le_of_le_one_right (by positivity) Hy).trans (mul_le_of_le_one_right (sq_nonneg _) Hx)
  have hl := gaussianTruncatedSup_lipschitz_of_energy A x y σ henergy
  have he (z : GSpace (m*n)) : f z = matrixCubeOperator (gaussianMatrix A z) := by
    have H (u : P) : (∑ ij : Fin m×Fin n,A ij.1 ij.2*x u ij.2*y u ij.1*z (finProdFinEquiv ij)) =
        massBilinear (gaussianMatrix A z) (x u) (y u) := gaussianBilinear_eq A z _ _
    dsimp [f,gaussianTruncatedSup]
    simp_rw [H]
    have hb (u : P) : |massBilinear (gaussianMatrix A z) (x u) (y u)| ≤ matrixCubeOperator (gaussianMatrix A z) :=
      cube_massBilinear_le _ u.1 u.2
    exact le_antisymm (ciSup_le hb) (cube_operator_le_of_bilinear _ (fun u v=>le_ciSup ⟨_,Set.forall_mem_range.mpr hb⟩ (u,v)))
  rw [show (fun z=>matrixCubeOperator (gaussianMatrix A z)) = f from funext (fun z=>(he z).symm)]
  exact hl

theorem theoremC_infinityOne_scale_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ=>g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) :
    (∀ᵐ ω ∂μ, infiniteSectionNormFromInfinity (fun i j=>A i j*g i j ω) 1 < ⊤) ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ, 0 < N →
        matrixDualOne 1 (fun (i j : Fin N)=>A j i)+matrixDualOne 1 (fun (i j : Fin N)=>A i j) ≤ S := by
  have hzero (B : Fin 0 → Fin 0 → ℝ) : matrixCubeOperator B = 0 := by
    letI : Nonempty (MatrixCube 0) := ⟨matrixCubeZero 0⟩
    simp [matrixCubeOperator,matrixTotalTest]
  have H := sectionGaussian_general_mean_iff μ A g hg hind hlaw (fun _=>matrixCubeOperator)
    (fun _=>matrixCubeOperator_continuous.measurable) (fun _=>matrixCubeOperator_nonneg)
    (fun M n k hk=>sectionCubeOperator_monotone M hk) hzero
    (fun _=>(theoremB_cube_gaussian_memLp _).integrable (by norm_num))
    (fun _ M hM hm=>⟨_,cube_gaussian_mean_lipschitz _ M hM hm⟩)
  unfold infiniteSectionNormFromInfinity
  simp_rw [matrixFromInfinity_one_eq]
  change (∀ᵐ ω ∂μ,generalSectionNorm (fun _=>matrixCubeOperator) (fun i j=>A i j*g i j ω) < ⊤) ↔ _
  rw [H]
  obtain ⟨C,hC,HB⟩ := theoremB_infinityOne
  have hγ := gaussianMomentFactor_one_pos
  constructor
  · rintro ⟨D,hD,HD⟩
    refine ⟨2*D/gaussianMomentFactor 1,by positivity,?_⟩
    intro N hN
    letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    apply (le_div_iff₀ hγ).mpr
    have HH := (HB N N (fun i j=>A i j)).1
    linarith [HD N,HH]
  · rintro ⟨D,hD,HD⟩
    refine ⟨C*D,mul_nonneg hC hD,?_⟩
    intro N
    by_cases hN : N=0
    · subst N
      simp_rw [hzero,integral_zero]
      positivity
    letI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
    exact (HB N N (fun i j=>A i j)).2.trans (mul_le_mul_of_nonneg_left (HD N (Nat.pos_of_ne_zero hN)) hC)

#print axioms cube_massBilinear_le
#print axioms cube_operator_le_of_bilinear
#print axioms cube_gaussian_mean_lipschitz
#print axioms theoremC_infinityOne_scale_iff
end
end APSS

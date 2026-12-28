import APSS_SectionRankedCriterion
import APSS_TheoremBDualEndpoints

open Set MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- A finite square block of an infinite iid Gaussian array has the
standard Euclidean product law, in the matrix coordinate enumeration. -/
theorem sectionGaussian_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) (N : ℕ) :
    let F : Ω → GSpace (N*N) := fun ω =>
      (EuclideanSpace.equiv (Fin (N*N)) ℝ).symm
        (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
    Measurable F ∧ μ.map F = stdGaussianE (N*N) := by
  intro F
  let e : Fin (N*N) → ℕ×ℕ := fun k =>
    ((finProdFinEquiv.symm k).1.val,(finProdFinEquiv.symm k).2.val)
  have he : Function.Injective e := by
    intro i j h
    apply finProdFinEquiv.symm.injective
    apply Prod.ext
    · exact Fin.ext (congrArg Prod.fst h)
    · exact Fin.ext (congrArg Prod.snd h)
  have hF : Measurable F := by dsimp [F]; fun_prop
  refine ⟨hF,?_⟩
  have H := (iIndepFun_iff_map_fun_eq_pi_map
    (fun k : Fin (N*N) => (hg (e k).1 (e k).2).aemeasurable)).mp (hind.precomp he)
  simp_rw [hlaw] at H
  change μ.map (fun ω k => g (e k).1 (e k).2 ω) = stdGaussianPi (N*N) at H
  change μ.map ((EuclideanSpace.equiv (Fin (N*N)) ℝ).symm ∘
    (fun ω k => g (e k).1 (e k).2 ω)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),H]
  rfl

/-- Exact identity of each finite section's first moment with the finite
Gaussian matrix model used in Theorem B. -/
theorem sectionGaussian_moment_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1) (N : ℕ)
    {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q) :
    (∫⁻ ω, ENNReal.ofReal (matrixOperator p q (fun (i j : Fin N) => A i j*g i j ω)) ∂μ) =
    ENNReal.ofReal (∫ z, matrixOperator p q (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) := by
  let F : Ω → GSpace (N*N) := fun ω =>
    (EuclideanSpace.equiv (Fin (N*N)) ℝ).symm
      (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
  have H := sectionGaussian_law μ g hg hind hlaw N
  change Measurable F ∧ μ.map F = stdGaussianE (N*N) at H
  let B : Fin N → Fin N → ℝ := fun i j => A i j
  let f := fun z => matrixOperator p q (gaussianMatrix B z)
  have hfi : Integrable f (stdGaussianE (N*N)) := gaussianMatrix_operator_integrable B hp hq
  have hfm : Measurable f := matrixOperator_measurable hp (by linarith)
    (fun i j z => gaussianMatrix B z i j) (gaussianMatrix_measurable B)
  change _ = ENNReal.ofReal (∫ z, f z ∂stdGaussianE (N*N))
  rw [ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun z => matrixOperator_nonneg hp (by linarith) _)),
    ← H.2,lintegral_map hfm.ennreal_ofReal H.1]
  apply lintegral_congr
  intro ω
  congr 2
  funext i j
  have E : finProdFinEquiv.symm (finProdFinEquiv (i,j)) = (i,j) :=
    Equiv.symm_apply_apply _ _
  change A i j*g i j ω =
    A i j*g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.val
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2.val ω
  rw [E]

/-- General sufficient section principle for Gaussian matrices, using any
uniform finite first-moment bound from the finite theorem. -/
theorem sectionGaussian_sufficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → ℝ) (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q C : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (hC : ∀ N : ℕ, (∫ z, matrixOperator p q
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C) :
    (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*g i j ω) p q ∂μ) ≤ ENNReal.ofReal C ∧
      ∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S := by
  have H := infiniteSectionNorm_moment μ (fun i j ω => A i j*g i j ω) hp
    (show 0 < q by linarith) (show (0:ℝ)<1 by norm_num)
    (fun i j => measurable_const.mul (hg i j)) (C := ENNReal.ofReal C)
    (fun n => by
      simp only [Real.rpow_one]
      rw [sectionGaussian_moment_eq μ A g hg hind hlaw n hp hq]
      exact ENNReal.ofReal_le_ofReal (hC n))
  exact ⟨by simpa only [ENNReal.rpow_one] using H.1,H.2 ENNReal.ofReal_lt_top⟩

#print axioms sectionGaussian_law
#print axioms sectionGaussian_moment_eq
#print axioms sectionGaussian_sufficient
end
end APSS

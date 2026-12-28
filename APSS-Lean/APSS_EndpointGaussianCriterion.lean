import APSS_GaussianNormSectionTransfer
import APSS_EndpointSectionZeroOne
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem sectionGaussian_functional_eq {Ω : Type*} [MeasurableSpace Ω]
    (g : ℕ → ℕ → Ω → ℝ) (A : ℕ → ℕ → ℝ) (n : ℕ)
    (ω : Ω) (N : (Fin n → Fin n → ℝ) → ℝ) :
    N (gaussianMatrix (fun (i j : Fin n) => A i j)
      ((EuclideanSpace.equiv (Fin (n*n)) ℝ).symm
        (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω))) =
    N (fun i j => A i j*g i j ω) := by
  congr 1
  funext i j
  change A i j*g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.val
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2.val ω = A i j*g i j ω
  rw [Equiv.symm_apply_apply]

theorem sectionGaussian_general_mean_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ)
    (hN : ∀ n, Measurable (N n)) (h0 : ∀ n B, 0 ≤ N n B)
    (hmono : ∀ (M : ℕ → ℕ → ℝ) n k, n ≤ k →
      N n (fun i j => M i j) ≤ N k (fun i j => M i j))
    (hzero : ∀ B, N 0 B = 0)
    (hi : ∀ n, Integrable (fun z => N n (gaussianMatrix (fun (i j : Fin n) => A i j) z)) (stdGaussianE (n*n)))
    (hlip : ∀ n (M : ℝ), 0 < M →
      (∫ z, N n (gaussianMatrix (fun (i j : Fin n) => A i j) z) ∂stdGaussianE (n*n)) ≤ M →
      ∃ h : 0 ≤ M/gaussianMomentFactor 1,
        LipschitzWith ⟨M/gaussianMomentFactor 1,h⟩
          (fun z => N n (gaussianMatrix (fun (i j : Fin n) => A i j) z))) :
    (∀ᵐ ω ∂μ, generalSectionNorm N (fun i j => A i j*g i j ω) < ⊤) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (∫ z, N n (gaussianMatrix (fun (i j : Fin n) => A i j) z)
        ∂stdGaussianE (n*n)) ≤ C := by
  let F : ∀ n, Ω → GSpace (n*n) := fun n ω =>
    (EuclideanSpace.equiv (Fin (n*n)) ℝ).symm
      (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
  let f : ∀ n, GSpace (n*n) → ℝ := fun n z =>
    N n (gaussianMatrix (fun (i j : Fin n) => A i j) z)
  have hF (n : ℕ) : Measurable (F n) ∧ μ.map (F n) = stdGaussianE (n*n) :=
    sectionGaussian_law μ g hg hind hlaw n
  have hf (n : ℕ) : Measurable (f n) := (hN n).comp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => gaussianMatrix_measurable _ i j)
  have Eq (n : ℕ) (ω : Ω) : f n (F n ω) = N n (fun i j => A i j*g i j ω) :=
    sectionGaussian_functional_eq g A n ω (N n)
  have H := gaussianNorm_section_mean_iff μ (fun n => n*n) F f
    (fun n => (hF n).1) (fun n => (hF n).2) hf hi (fun n z => h0 n _)
    (fun n k hnk ω => by rw [Eq,Eq]; exact hmono (fun i j => A i j*g i j ω) n k hnk)
    (fun n hn => by
      have h : n = 0 := by
        by_contra h
        exact (Nat.mul_ne_zero h h) hn
      subst n
      simp [f,hzero])
    hlip
  simp_rw [Eq] at H
  exact H

theorem sectionGaussian_general_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ)
    (M : ℕ → ℕ → Ω → ℝ) (E S : ℕ → ℝ)
    (hmean : (∀ᵐ ω ∂μ, generalSectionNorm N (fun i j => M i j ω) < ⊤) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n, E n ≤ C)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (h : ∀ n, c*S n ≤ E n ∧ E n ≤ C*S n) :
    (∀ᵐ ω ∂μ, generalSectionNorm N (fun i j => M i j ω) < ⊤) ↔
      ∃ D : ℝ, 0 ≤ D ∧ ∀ n, S n ≤ D := by
  rw [hmean]
  constructor
  · rintro ⟨D,hD,hE⟩
    exact ⟨D/c,div_nonneg hD hc.le,fun n => (le_div_iff₀ hc).mpr
      (by rw [mul_comm]; exact (h n).1.trans (hE n))⟩
  · rintro ⟨D,hD,hS⟩
    exact ⟨C*D,mul_nonneg hC hD,fun n => (h n).2.trans
      (mul_le_mul_of_nonneg_left (hS n) hC)⟩

#print axioms sectionGaussian_functional_eq
#print axioms sectionGaussian_general_mean_iff
#print axioms sectionGaussian_general_transfer
end
end APSS

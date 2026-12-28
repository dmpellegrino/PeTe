import APSS_SectionQOneLip
import APSS_GaussianNormSectionTransfer
import APSS_TheoremBPOneExact

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem sectionGaussian_qone_mean_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p : ℝ} (hp : 0 < p) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p 1 < ⊤) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∫ z, matrixOperator p 1 (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C := by
  let F (N : ℕ) : Ω → GSpace (N*N) := fun ω =>
    (EuclideanSpace.equiv (Fin (N*N)) ℝ).symm
      (fun k => g (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2.val ω)
  let f (N : ℕ) := fun z => matrixOperator p 1 (gaussianMatrix (fun (i j : Fin N) => A i j) z)
  have hF (N : ℕ) : Measurable (F N) ∧ μ.map (F N) = stdGaussianE (N*N) :=
    sectionGaussian_law μ g hg hind hlaw N
  have he (N : ℕ) (ω : Ω) : f N (F N ω) =
      matrixOperator p 1 (fun (i j : Fin N) => A i j*g i j ω) := by
    have E : gaussianMatrix (fun (i j : Fin N) => A i j) (F N ω) =
        (fun (i j : Fin N) => A i j*g i j ω) := by
      funext i j
      change A i j*g (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1.val
        (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2.val ω = A i j*g i j ω
      rw [Equiv.symm_apply_apply]
    exact congrArg (matrixOperator p 1) E
  have hf (N : ℕ) : Measurable (f N) := matrixOperator_measurable hp (by norm_num)
      (fun i j z => gaussianMatrix (fun (i j : Fin N) => A i j) z i j)
      (gaussianMatrix_measurable _)
  have hi (N : ℕ) : Integrable (f N) (stdGaussianE (N*N)) :=
    gaussianMatrix_operator_integrable _ hp le_rfl
  have hzero (N : ℕ) (hN : N*N=0) : (∫ z, f N z ∂stdGaussianE (N*N)) ≤ 0 := by
    have hN' : N = 0 := by simpa using hN
    subst N
    have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
      funext i; exact Fin.elim0 i
    dsimp [f]
    simp_rw [E,qone_operator_zero hp,integral_zero]
    exact le_rfl
  have hmono (N K : ℕ) (hNK : N ≤ K) (ω : Ω) : f N (F N ω) ≤ f K (F K ω) := by
    rw [he,he]
    exact sectionOperator_monotone (fun i j => A i j*g i j ω) hp (by norm_num) hNK
  have H := gaussianNorm_section_mean_iff μ (fun N => N*N) F f
    (fun N => (hF N).1) (fun N => (hF N).2) hf hi
    (fun N z => matrixOperator_nonneg hp (by norm_num) _) hmono hzero
    (fun N M hM hmean => ⟨_,sectionGaussian_qone_mean_lipschitz _ hp M hM hmean⟩)
  simp_rw [he] at H
  exact H

theorem sectionGaussian_qone_necessary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p : ℝ} (hp : 0 < p)
    (hfin : ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p 1 < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (∫ z, matrixOperator p 1 (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C :=
  (sectionGaussian_qone_mean_iff μ A g hg hind hlaw hp).mp hfin

def sectionQOneScale {m n : ℕ} (p : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  if p = 1 then theoremBPOneLowScale 1 A
  else matrixDOne p 1 A + matrixDualOne (p/(p-1)) A

theorem sectionQOne_finite_two_sided {p : ℝ} (hp : 1 ≤ p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
      (A : Fin m → Fin n → ℝ),
      c*sectionQOneScale p A ≤
        (∫ z, matrixOperator p 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
      (∫ z, matrixOperator p 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
        C*sectionQOneScale p A := by
  by_cases he : p=1
  · subst p
    exact ⟨theoremBLowerConstant/2,3,by positivity [theoremBLowerConstant_pos],by norm_num,
      fun m n hm hn A => by
        simpa [sectionQOneScale] using theoremB_pone_subquadratic_exact (Nat.mul_pos hm hn) A (q:=1) le_rfl (by norm_num)⟩
  · have hp' : 1 < p := lt_of_le_of_ne hp (Ne.symm he)
    obtain ⟨C,hC,H⟩ := theoremB_qone_two_sided hp'
    refine ⟨gaussianMomentFactor 1/2,C,by positivity [sectionGaussian_absMean_pos],hC,?_⟩
    intro m n hm hn A
    letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨hL,hU⟩ := H m n A
    simp only [sectionQOneScale,if_neg he]
    exact ⟨by linarith, hU⟩

theorem theoremC_qone_scale_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p : ℝ} (hp : 1 ≤ p) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p 1 < ⊤) ↔
      ∃ S : ℝ, 0 ≤ S ∧ ∀ N : ℕ, 0 < N →
        sectionQOneScale p (fun (i j : Fin N) => A i j) ≤ S := by
  have hp0 : 0 < p := by linarith
  rw [sectionGaussian_qone_mean_iff μ A g hg hind hlaw hp0]
  obtain ⟨c,C,hc,hC,H⟩ := sectionQOne_finite_two_sided hp
  constructor
  · rintro ⟨D,hD,hmean⟩
    exact ⟨D/c,div_nonneg hD hc.le,fun N hN => (le_div_iff₀ hc).mpr
      (by rw [mul_comm]; exact (H N N hN hN _).1.trans (hmean N))⟩
  · rintro ⟨D,hD,hscale⟩
    refine ⟨C*D,mul_nonneg hC hD,?_⟩
    intro N
    by_cases hN : N=0
    · subst N
      have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
        funext i; exact Fin.elim0 i
      simp_rw [E,qone_operator_zero hp0,integral_zero]
      positivity
    · have hN' : 0 < N := Nat.pos_of_ne_zero hN
      exact (H N N hN' hN' _).2.trans (mul_le_mul_of_nonneg_left (hscale N hN') hC)

#print axioms sectionGaussian_qone_mean_iff
#print axioms sectionGaussian_qone_necessary
#print axioms sectionQOne_finite_two_sided
#print axioms theoremC_qone_scale_iff
end
end APSS

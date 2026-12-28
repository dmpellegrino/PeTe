import APSS_TheoremBQBelowP
import APSS_PittFiniteComparison
import APSS_SectionRankedNecessaryCriteria
import APSS_SectionZeroOne
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

def conjectureB_squareScale {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup p q A +
  gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j)

theorem conjectureB_below_diagonal {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)] (A : Fin m → Fin n → ℝ),
        c * conjectureB_squareScale p q A ≤
          (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ∧
        (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
          C * conjectureB_squareScale p q A := by
  obtain ⟨C,hC,H⟩ := theoremB_qbelowp hq hqp
  refine ⟨gaussianMomentFactor 1/2,C,by positivity [sectionGaussian_absMean_pos],hC,?_⟩
  intro m n _ _ A
  constructor
  · have h := theoremB_D1D2_lower A (hq.trans hqp) hq
    unfold conjectureB_squareScale
    linarith
  · have h := H m n A
    rw [pitt_DOne_grid_eq, pitt_dualSup_grid_eq (fun j i=>A i j) (q/(q-1)) (p/(p-1))] at h
    exact h

theorem conjectureC_below_diagonal_sufficient {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hq : 1 < q) (hqp : q < p)
    (hD1 : infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤)
    (hD2 : infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤) :
    ∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤ := by
  have hp := hq.trans hqp
  have hpt : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  obtain ⟨c,C,hc,hC,H⟩ := conjectureB_below_diagonal hq hqp
  let D₁ := Real.sqrt (infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2)).toReal
  let D₂ := Real.sqrt (infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2)).toReal
  have HD1 (N : ℕ) : gridSquareFunctionSup p q (fun (i j : Fin N) => A i j) ≤ D₁ := by
    apply sectionSquare_bound hpt.left_pos hqv.left_pos A (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD1.ne]
  have HD2 (N : ℕ) : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun (j i : Fin N) => A i j) ≤ D₂ := by
    apply sectionSquare_bound hqv.right_pos hpt.right_pos (fun j i => A i j) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hD2.ne]
  have hm (N : ℕ) : (∫ z, matrixOperator p q
      (gaussianMatrix (fun (i j : Fin N) => A i j) z) ∂stdGaussianE (N*N)) ≤ C*(D₁+D₂) := by
    by_cases hN : N = 0
    · subst N
      have E (z : GSpace (0*0)) : (gaussianMatrix (fun (i j : Fin 0) => A i j) z) = 0 := by
        funext i; exact Fin.elim0 i
      simp_rw [E,matrixOperator_zero hpt.left_pos hqv,integral_zero]
      exact mul_nonneg hC (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · letI : Nonempty (Fin N) := ⟨⟨0,Nat.pos_of_ne_zero hN⟩⟩
      exact (H N N (fun i j => A i j)).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add (HD1 N) (HD2 N)) hC)
  filter_upwards [(sectionGaussian_sufficient μ A g hg hind hlaw hpt.left_pos hq.le hm).2] with ω hω
  exact (infiniteSectionNorm_finite_iff _ hpt.left_pos hqv.left_pos).mpr hω

theorem conjectureC_below_diagonal_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    (∀ᵐ ω ∂μ, infiniteSectionNorm (fun i j => A i j*g i j ω) p q < ⊤) ↔
      infiniteSectionNorm (fun i j => (A i j)^2) (p/2) (q/2) < ⊤ ∧
      infiniteSectionNorm (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) < ⊤ :=
  ⟨sectionGaussian_necessary_square μ A g hg hind hlaw (hq.trans hqp) hq,
    fun h => conjectureC_below_diagonal_sufficient μ A g hg hind hlaw hq hqp h.1 h.2⟩

#print axioms conjectureB_below_diagonal
#print axioms conjectureC_below_diagonal_sufficient
#print axioms conjectureC_below_diagonal_iff
end
end APSS

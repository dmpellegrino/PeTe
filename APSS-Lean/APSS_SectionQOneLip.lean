import APSS_SectionGaussianNecessity
import APSS_TheoremBQOneGaussian

open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- At output exponent 1 the dual test class is the cube, not a finite power ball. -/
theorem qone_massBilinear_le_operator {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) (y : rectangleDualBall m 1)
    (hx : ∑ j, |x j|^p ≤ 1) : |massBilinear A x y.val| ≤ matrixOperator p 1 A := by
  let v : Fin m → ℝ := fun i => ∑ j, A i j*x j
  have hB : massBilinear A x y.val = ∑ i, v i*y.val i := by
    unfold massBilinear
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_mul _ _ _).symm
  rw [hB]
  refine (rectangleDualBall_le (b := 1) le_rfl v y).trans ?_
  unfold matrixOperator
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  exact le_csSup (matrixPowerSup_bdd hp (by norm_num) A)
    (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)

theorem qone_operator_le_of_massBilinear {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (h : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) →
       ∀ y : rectangleDualBall m 1, |massBilinear A x y.val| ≤ C) :
    matrixOperator p 1 A ≤ C := by
  haveI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixOperator matrixPowerSup
  simp only [one_div,inv_one,Real.rpow_one]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let v : Fin m → ℝ := fun i => ∑ j, A i j*x.val j
  obtain ⟨y,hy⟩ := rectangleDualBall_attains (b:=1) le_rfl v
  have hB : massBilinear A x.val y.val = ∑ i, v i*y.val i := by
    unfold massBilinear
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.sum_mul _ _ _).symm
  have H := h x.val x.property y
  rw [hB,hy,abs_of_nonneg (by positivity)] at H
  simpa [matrixRowPower,v] using H

theorem qone_operator_zero {m n : ℕ} {p : ℝ} (hp : 0 < p) :
    matrixOperator p 1 (0 : Fin m → Fin n → ℝ) = 0 := by
  apply le_antisymm _ (matrixOperator_nonneg hp (by norm_num) _)
  apply qone_operator_le_of_massBilinear _ hp le_rfl
  simp [massBilinear]

theorem qone_operator_add_le {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) :
    matrixOperator p 1 (A+B) ≤ matrixOperator p 1 A + matrixOperator p 1 B := by
  apply qone_operator_le_of_massBilinear _ hp (add_nonneg (matrixOperator_nonneg hp (by norm_num) _) (matrixOperator_nonneg hp (by norm_num) _))
  intro x hx y
  rw [massBilinear_add_matrix]
  exact (abs_add_le _ _).trans (add_le_add (qone_massBilinear_le_operator A hp x y hx) (qone_massBilinear_le_operator B hp x y hx))

/-- Gaussian norm as a supremum of feasible bilinear linear tests, valid at q=1. -/
theorem qone_gaussian_operator_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (σ : ℝ≥0)
    (henergy : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) →
      ∀ y : rectangleDualBall m 1,
      (∑ i, ∑ j, (A i j)^2*(x j)^2*(y.val i)^2) ≤ (σ:ℝ)^2) :
    LipschitzWith σ (fun z => matrixOperator p 1 (gaussianMatrix A z)) := by
  let P := MatrixTestBall n p × rectangleDualBall m 1
  letI : Nonempty (rectangleDualBall m 1) := rectangleDualBall_nonempty m le_rfl
  let y0 : rectangleDualBall m 1 := Classical.choice inferInstance
  letI : Nonempty P := ⟨matrixTestZero n p hp,y0⟩
  let x : P → Fin n → ℝ := fun u => u.1.val
  let y : P → Fin m → ℝ := fun u => u.2.val
  let f := gaussianTruncatedSup A x y
  have hE (u : P) : (∑ i, ∑ j, (A i j)^2*(x u j)^2*(y u i)^2) ≤ (σ:ℝ)^2 :=
    henergy _ u.1.property u.2
  have hlip : LipschitzWith σ f := gaussianTruncatedSup_lipschitz_of_energy A x y σ hE
  have he (z : GSpace (m*n)) : f z = matrixOperator p 1 (gaussianMatrix A z) := by
    have H (u : P) : (∑ ij : Fin m × Fin n, A ij.1 ij.2*x u ij.2*y u ij.1*z (finProdFinEquiv ij)) =
        massBilinear (gaussianMatrix A z) (x u) (y u) := by
      exact gaussianBilinear_eq A z (x u) (y u)
    dsimp [f,gaussianTruncatedSup]
    simp_rw [H]
    have hbd (u : P) : |massBilinear (gaussianMatrix A z) (x u) (y u)| ≤
        matrixOperator p 1 (gaussianMatrix A z) :=
      qone_massBilinear_le_operator _ hp _ u.2 u.1.property
    apply le_antisymm
    · exact ciSup_le hbd
    · apply qone_operator_le_of_massBilinear _ hp
        (show 0 ≤ ⨆ u, |massBilinear (gaussianMatrix A z) (x u) (y u)| from
          (abs_nonneg _).trans (le_ciSup ⟨_,Set.forall_mem_range.mpr hbd⟩
            (matrixTestZero n p hp,y0)))
      intro u hu w
      exact le_ciSup ⟨_,Set.forall_mem_range.mpr hbd⟩ (⟨u,hu⟩,w)
  rw [show (fun z => matrixOperator p 1 (gaussianMatrix A z)) = f from funext (fun z => (he z).symm)]
  exact hlip

/-- Mean dominates every standard deviation of the cube-bilinear tests. -/
theorem sectionGaussian_qone_energy_mean {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) (y : rectangleDualBall m 1)
    (hx : ∑ j, |x j|^p ≤ 1) :
    Real.sqrt (∑ i, ∑ j, (A i j)^2*(x j)^2*(y.val i)^2)*gaussianMomentFactor 1 ≤
      ∫ z, matrixOperator p 1 (gaussianMatrix A z) ∂stdGaussianE (m*n) := by
  let μ := stdGaussianE (m*n)
  let b : Fin m × Fin n → ℝ := fun ij => A ij.1 ij.2*x ij.2*y.val ij.1
  let g := fun (ij : Fin m×Fin n) (z : GSpace (m*n)) => z (finProdFinEquiv ij)
  have hind := (stdGaussianE_coord_independent (m*n)).precomp
    (finProdFinEquiv.injective : Function.Injective (finProdFinEquiv : Fin m×Fin n ≃ Fin (m*n)))
  have hg : ∀ ij, μ.map (g ij) = gaussianReal 0 1 := fun ij => stdGaussianE_coord_law _ _
  have hi := gaussian_weighted_power_integrable hind hg b (p := 1) (by norm_num)
  have H := gaussian_weighted_power_integral hind hg b 1 (by norm_num)
  simp only [Real.rpow_one] at hi H
  have He : (∑ ij : Fin m×Fin n, (b ij)^2) = ∑ i, ∑ j, (A i j)^2*(x j)^2*(y.val i)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    ring
  have hdom (z : GSpace (m*n)) : |∑ ij, b ij*g ij z| ≤ matrixOperator p 1 (gaussianMatrix A z) := by
    change |∑ ij, A ij.1 ij.2*x ij.2*y.val ij.1*z (finProdFinEquiv ij)| ≤ _
    rw [gaussianBilinear_eq]
    exact qone_massBilinear_le_operator _ hp x y hx
  have Hmean := integral_mono hi (gaussianMatrix_operator_integrable A hp le_rfl) hdom
  rw [H,He] at Hmean
  simpa [gaussianMomentFactor] using Hmean

/-- Endpoint relative Lipschitz estimate, including p=1. -/
theorem sectionGaussian_qone_mean_lipschitz {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (M : ℝ) (hM : 0 < M)
    (hmean : (∫ z, matrixOperator p 1 (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤ M) :
    LipschitzWith ⟨M/gaussianMomentFactor 1,by positivity [sectionGaussian_absMean_pos]⟩
      (fun z => matrixOperator p 1 (gaussianMatrix A z)) := by
  apply qone_gaussian_operator_lipschitz A hp
  intro x hx y
  have H := (sectionGaussian_qone_energy_mean A hp x y hx).trans hmean
  have H' := (le_div_iff₀ sectionGaussian_absMean_pos).mpr H
  have H'' := pow_le_pow_left₀ (Real.sqrt_nonneg _) H' 2
  rw [Real.sq_sqrt (by positivity)] at H''
  exact H''

#print axioms qone_massBilinear_le_operator
#print axioms qone_operator_le_of_massBilinear
#print axioms qone_operator_zero
#print axioms qone_operator_add_le
#print axioms qone_gaussian_operator_lipschitz
#print axioms sectionGaussian_qone_energy_mean
#print axioms sectionGaussian_qone_mean_lipschitz
end
end APSS

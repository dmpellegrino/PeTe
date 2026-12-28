import APSS_GridUniformNormalization
import APSS_GridOperatorBridge

open MeasureTheory GaussianMeasure Set
open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Finite Minkowski, followed by domination of the error norm by its L1 norm. -/
theorem rectangle_minkowski_error {ι : Type*} (S : Finset ι) (F f r : ι → ℝ)
    {b : ℝ} (hb : 1 ≤ b)
    (hF : ∀ k ∈ S, 0 ≤ F k) (hf : ∀ k ∈ S, 0 ≤ f k) (hr : ∀ k ∈ S, 0 ≤ r k)
    (h : ∀ k ∈ S, F k ≤ f k+r k) :
    (∑ k ∈ S, (F k)^b)^(1/b) ≤ (∑ k ∈ S, (f k)^b)^(1/b) + ∑ k ∈ S, r k := by
  have hb0 : 0 < b := by linarith
  have H := Real.Lp_add_le_of_nonneg S (f := f) (g := r) hb hf hr
  classical
  let r' := fun k => if k ∈ S then r k else 0
  have hn (k : ι) : 0 ≤ r' k := by
    by_cases hk : k ∈ S <;> simp [r',hk,hr]
  have H' : (∑ k ∈ S, (r k)^b) ≤ (∑ k ∈ S, r k)^b := by
    have h1 : (∑ k ∈ S, (r' k)^b) = ∑ k ∈ S, (r k)^b :=
      Finset.sum_congr rfl fun k hk => by simp [r',hk]
    have h2 : (∑ k ∈ S, r' k) = ∑ k ∈ S, r k :=
      Finset.sum_congr rfl fun k hk => by simp [r',hk]
    rw [←h1,←h2]
    exact matrix_sum_power_le S r' b hb hn
  have Hr := Real.rpow_le_rpow (Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hr i hi) _) H'
    (by positivity : 0 ≤ 1/b)
  rw [← Real.rpow_mul (Finset.sum_nonneg hr),mul_one_div_cancel hb0.ne',Real.rpow_one] at Hr
  exact (Real.rpow_le_rpow (Finset.sum_nonneg fun k hk => Real.rpow_nonneg (hF k hk) _)
    (Finset.sum_le_sum fun k hk => Real.rpow_le_rpow (hF k hk) (h k hk) (by linarith))
    (by positivity : 0 ≤ 1/b)).trans (H.trans (add_le_add le_rfl Hr))

/-- Sum over disjoint row sets; rows outside the union vanish. -/
theorem rectangle_sum_eq {ι : Type*} {m : ℕ} (S : Finset ι)
    (I : ι → Finset (Fin m)) (hI : Set.PairwiseDisjoint (↑S) I)
    (w : Fin m → ℝ) (hw : ∀ i, (∀ k ∈ S, i ∉ I k) → w i = 0) :
    ∑ i, w i = ∑ k ∈ S, ∑ i ∈ I k, w i := by
  classical
  rw [← Finset.sum_biUnion hI]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  apply hw
  intro k hk hik
  exact hi (Finset.mem_biUnion.mpr ⟨k,hk,hik⟩)

/-- A norm on a fixed set of rows. -/
def rectangleOutput {m n : ℕ} (b : ℝ) (M : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (x : Fin n → ℝ) : ℝ :=
  (∑ i ∈ I, |∑ j, M i j*x j|^b)^(1/b)

def rectangleSquareOutput {m n : ℕ} (b : ℝ) (C : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (x : Fin n → ℝ) : ℝ :=
  (∑ i ∈ I, (rowSquare C x i)^b)^(1/b)

theorem rectangleOutput_nonneg {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (b : ℝ) (I : Finset (Fin m)) (x : Fin n → ℝ) :
    0 ≤ rectangleOutput b M I x := by unfold rectangleOutput; positivity

theorem rectangleSquareOutput_nonneg {m n : ℕ} (C : Fin m → Fin n → ℝ)
    (b : ℝ) (I : Finset (Fin m)) (x : Fin n → ℝ) :
    0 ≤ rectangleSquareOutput b C I x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _) _

/-- Finite operator norm controlled by a uniform output norm bound. -/
theorem rectangle_operator_le_output_bound {m n : ℕ} (M : Fin m → Fin n → ℝ)
    {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) (hK : 0 ≤ K)
    (h : ∀ x : Fin n → ℝ, (∑ j, |x j|^a ≤ 1) →
      (∑ i, |∑ j, M i j*x j|^b)^(1/b) ≤ K) :
    matrixOperator a b M ≤ K := by
  have H : matrixPowerSup a b M ≤ K^b := by
    unfold matrixPowerSup
    letI : Nonempty (MatrixTestBall n a) := ⟨matrixTestZero n a ha⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have H' := Real.rpow_le_rpow (by positivity)
      (h x.val x.property) hb.le
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hb.ne',Real.rpow_one] at H'
    exact H'
  unfold matrixOperator
  have H' := Real.rpow_le_rpow (matrixPowerSup_nonneg ha hb M) H (by positivity : 0 ≤ 1/b)
  rwa [← Real.rpow_mul hK,mul_one_div_cancel hb.ne',Real.rpow_one] at H'

/-- Deterministic part of the rectangular lemma. The absorption coefficient
is exactly 1/2. It is conditional solely on the local row-set estimates. -/
theorem rectangle_operator_assembly {ι : Type*} {m n : ℕ}
    (S : Finset ι) (I : ι → Finset (Fin m)) (hI : Set.PairwiseDisjoint (↑S) I)
    (M C : Fin m → Fin n → ℝ) (hM : ∀ i j, (∀ k ∈ S, i ∉ I k) → M i j = 0)
    {a b γ : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hγ : 0 ≤ γ)
    (N R : ι → ℝ) (hN : ∀ k ∈ S, 0 < N k) (hR : ∀ k ∈ S, 0 ≤ R k)
    (hs : ∑ k ∈ S, (N k)⁻¹ ≤ 2)
    (hlocal : ∀ x : Fin n → ℝ, (∑ j, |x j|^a ≤ 1) → ∀ k ∈ S,
      rectangleOutput b M (I k) x ≤
        γ*rectangleSquareOutput b C (I k) x + R k + matrixOperator a b M/(4*N k)) :
    matrixOperator a b M ≤ 2*γ*gridSquareFunctionSup a b C+2*∑ k ∈ S, R k := by
  have hb0 : 0 < b := by linarith
  let D := gridSquareFunctionSup a b C
  let T := matrixOperator a b M
  have hD : 0 ≤ D := gridSquareFunctionSup_nonneg C ha hb0
  have hT : 0 ≤ T := matrixOperator_nonneg ha hb0 M
  have H : T ≤ γ*D + (∑ k ∈ S, R k) + T/2 := by
    apply rectangle_operator_le_output_bound M ha hb0
      (add_nonneg (add_nonneg (mul_nonneg hγ hD) (Finset.sum_nonneg hR)) (div_nonneg hT (by norm_num)))
    intro x hx
    let F := fun k => rectangleOutput b M (I k) x
    let f := fun k => γ*rectangleSquareOutput b C (I k) x
    let r := fun k => R k+T/(4*N k)
    have he : (∑ i, |∑ j, M i j*x j|^b)^(1/b) = (∑ k ∈ S, (F k)^b)^(1/b) := by
      congr 1
      have HF (k : ι) : (F k)^b = ∑ i ∈ I k, |∑ j, M i j*x j|^b := by
        dsimp [F,rectangleOutput]
        rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hb0.ne',Real.rpow_one]
      simp_rw [HF]
      apply rectangle_sum_eq S I hI
      intro i hi
      simp [hM i _ hi,Real.zero_rpow hb0.ne']
    rw [he]
    apply (rectangle_minkowski_error S F f r hb
      (fun k _ => rectangleOutput_nonneg M b (I k) x)
      (fun k _ => mul_nonneg hγ (rectangleSquareOutput_nonneg C b (I k) x))
      (fun k hk => add_nonneg (hR k hk) (div_nonneg hT (mul_nonneg (by norm_num) (hN k hk).le)))
      (fun k hk => by dsimp [F,f,r,T]; have H := hlocal x hx k hk; linarith)).trans
    rw [add_assoc]
    apply add_le_add
    · have HF (k : ι) : (f k)^b = γ^b*(∑ i ∈ I k, (rowSquare C x i)^b) := by
        dsimp [f,rectangleSquareOutput]
        have Hs : 0 ≤ (∑ i ∈ I k, (rowSquare C x i)^b) :=
          Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
        rw [Real.mul_rpow hγ (Real.rpow_nonneg Hs _),← Real.rpow_mul Hs,one_div_mul_cancel hb0.ne',Real.rpow_one]
      simp_rw [HF,←Finset.mul_sum]
      have hs0 : 0 ≤ (∑ k ∈ S, ∑ i ∈ I k, (rowSquare C x i)^b) :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _
      rw [Real.mul_rpow (Real.rpow_nonneg hγ _) hs0,← Real.rpow_mul hγ,mul_one_div_cancel hb0.ne',Real.rpow_one]
      apply mul_le_mul_of_nonneg_left _ hγ
      have Hs : (∑ k ∈ S, ∑ i ∈ I k, (rowSquare C x i)^b) ≤ D^b := by
        rw [←Finset.sum_biUnion hI]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _)).trans ?_
        exact gridSquareFunctionSup_test_power C ha hb0 x hx
      have H' := Real.rpow_le_rpow hs0 Hs (by positivity : 0 ≤ 1/b)
      rwa [←Real.rpow_mul hD,mul_one_div_cancel hb0.ne',Real.rpow_one] at H'
    · dsimp [r]
      rw [Finset.sum_add_distrib]
      apply add_le_add le_rfl
      have H' : (∑ k ∈ S, T/(4*N k)) = T/4*(∑ k ∈ S, (N k)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
        ring
      rw [H']
      calc
        _ ≤ T/4*2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = T/2 := by ring
  linarith

/-- Integration of the absorption bound. Given local envelope estimates of
expected size C0/N, one obtains the exact unconditional assembly constant
2γ D₁+4 C0. -/
theorem gaussian_rectangular_assembly {ι : Type*} {m n : ℕ}
    (S : Finset ι) (I : ι → Finset (Fin m)) (hI : Set.PairwiseDisjoint (↑S) I)
    (C : Fin m → Fin n → ℝ) (hC : ∀ i j, (∀ k ∈ S, i ∉ I k) → C i j = 0)
    {a b γ C0 : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hγ : 0 ≤ γ) (hC0 : 0 ≤ C0)
    (N : ι → ℝ) (hN : ∀ k ∈ S, 0 < N k) (hs : ∑ k ∈ S, (N k)⁻¹ ≤ 2)
    (R : ι → GSpace (m*n) → ℝ)
    (hRi : ∀ k ∈ S, Integrable (R k) (stdGaussianE (m*n)))
    (hR : ∀ k ∈ S, ∀ z, 0 ≤ R k z)
    (hRe : ∀ k ∈ S, (∫ z, R k z ∂stdGaussianE (m*n)) ≤ C0*(N k)⁻¹)
    (hlocal : ∀ z, ∀ x : Fin n → ℝ, (∑ j, |x j|^a ≤ 1) → ∀ k ∈ S,
      rectangleOutput b (gaussianMatrix C z) (I k) x ≤
        γ*rectangleSquareOutput b C (I k) x+R k z+matrixOperator a b (gaussianMatrix C z)/(4*N k)) :
    Integrable (fun z => matrixOperator a b (gaussianMatrix C z)) (stdGaussianE (m*n)) ∧
    (∫ z, matrixOperator a b (gaussianMatrix C z) ∂stdGaussianE (m*n)) ≤
      2*γ*gridSquareFunctionSup a b C+4*C0 := by
  let μ := stdGaussianE (m*n)
  letI : IsProbabilityMeasure μ := stdGaussianE_isProbabilityMeasure
  have hi := gaussianMatrix_operator_integrable C ha hb
  have hsumi : Integrable (fun z => ∑ k ∈ S, R k z) μ := integrable_finsetSum _ hRi
  have hdom (z : GSpace (m*n)) : matrixOperator a b (gaussianMatrix C z) ≤
      2*γ*gridSquareFunctionSup a b C+2*∑ k ∈ S, R k z :=
    rectangle_operator_assembly S I hI (gaussianMatrix C z) C
      (fun i j h => by simp [gaussianMatrix,hC i j h]) ha hb hγ N (fun k => R k z)
      hN (fun k hk => hR k hk z) hs (hlocal z)
  refine ⟨hi,(integral_mono hi ((integrable_const _).add (hsumi.const_mul 2)) hdom).trans ?_⟩
  change (∫ z, 2*γ*gridSquareFunctionSup a b C+2*∑ k ∈ S, R k z ∂μ) ≤ _
  rw [integral_add (integrable_const _) (hsumi.const_mul 2),integral_const]
  simp only [probReal_univ,one_smul]
  rw [integral_const_mul]
  have Hsum : (∫ z, ∑ k ∈ S, R k z ∂μ) = ∑ k ∈ S, ∫ z, R k z ∂μ :=
    integral_finsetSum _ hRi
  rw [Hsum]
  have H : (∑ k ∈ S, ∫ z, R k z ∂μ) ≤ 2*C0 := by
    calc
      _ ≤ ∑ k ∈ S, C0*(N k)⁻¹ := Finset.sum_le_sum hRe
      _ = C0*(∑ k ∈ S, (N k)⁻¹) := by rw [Finset.mul_sum]
      _ ≤ C0*2 := mul_le_mul_of_nonneg_left hs hC0
      _ = _ := mul_comm _ _
  linarith

#print axioms rectangle_minkowski_error
#print axioms rectangle_sum_eq
#print axioms rectangleOutput_nonneg
#print axioms rectangleSquareOutput_nonneg
#print axioms rectangle_operator_le_output_bound
#print axioms rectangle_operator_assembly
#print axioms gaussian_rectangular_assembly
end
end APSS

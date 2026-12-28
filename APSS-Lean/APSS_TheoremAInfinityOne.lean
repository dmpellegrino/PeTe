import APSS_TheoremAEndpoints

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem dualOne_matrix_scale {m n : ℕ} (A : Fin m → Fin n → ℝ) {s K : ℝ}
    (hs : 0 < s) (hK : 0 ≤ K) :
    matrixDualOne s (fun i j => K*A i j) = K*matrixDualOne s A := by
  unfold matrixDualOne
  rw [show matrixDualTest s (fun i j => K*A i j) (fun _ => 1) =
      matrixDualTest s A (fun _ => K*1) by
    unfold matrixDualTest
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring]
  exact matrixDualTest_scale hs A (fun _ => 1) K hK

/-- The infinity-to-one corner of Theorem A, with exact second moment. -/
theorem theoremA_infinity_one :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(2:ℝ)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(2:ℝ) ∂μ) ≤ K^(2:ℝ)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixCubeOperator (fun i j => A i j*Z i j ω)) 2 μ ≤
      C*K*(matrixDualOne 1 (fun j i => A i j)+matrixDualOne 1 A) := by
  let C : ℝ := 2*(2*((2:ℕ).factorial : ℝ)*Real.exp (1/2))^(1/(2:ℝ))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨2+C,by positivity,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hcenter
  have hindA : iIndepFun (fun (ij : Fin m × Fin n) ω => A ij.1 ij.2*Z ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun ij => measurable_const.mul measurable_id)
  have hX (i : Fin m) (j : Fin n) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^(2:ℝ)) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^(2:ℝ))
  have hcenterX (i : Fin m) (j : Fin n) : (∫ ω, A i j*Z i j ω ∂μ) = 0 := by
    rw [integral_const_mul,hcenter i j,mul_zero]
  have hvar (i : Fin m) (j : Fin n) : (∫ ω, (A i j*Z i j ω)^2 ∂μ) ≤ (K*A i j)^2 := by
    have Hv := theoremA_variance_from_moment μ (Z i j) le_rfl hK (hm i j) (hi i j) (hZ i j)
    simp_rw [mul_pow,integral_const_mul]
    calc
      _ ≤ (A i j)^2*K^2 := mul_le_mul_of_nonneg_left Hv (sq_nonneg _)
      _ = _ := mul_comm _ _
  have Habs := matrix_absorption_manuscript_infinity μ (fun i j ω => A i j*Z i j ω)
    (fun i j => K*A i j) hX hindA hiX hcenterX hvar
  change _ ≤ 2*matrixDualOne 1 (fun j i => K*A i j)+C*_ at Habs
  have Hd := dualOne_multiplier_moment μ A Z (s := 1) (r := 2) le_rfl le_rfl (by norm_num) hK hm hi hZ
  norm_num only [ENNReal.ofReal_ofNat] at Hd
  rw [dualOne_matrix_scale (fun j i => A i j) (by norm_num) hK] at Habs
  have hD1 : 0 ≤ matrixDualOne 1 (fun j i => A i j) := matrixDualTest_nonneg _ _ _
  have hD2 : 0 ≤ matrixDualOne 1 A := matrixDualTest_nonneg _ _ _
  refine Habs.trans ?_
  calc
    _ ≤ 2*(K*matrixDualOne 1 (fun j i => A i j))+C*(matrixDualOne 1 A*K) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left Hd hC)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK hD1) hC,mul_nonneg hK hD2]

#print axioms dualOne_matrix_scale
#print axioms theoremA_infinity_one
end
end APSS

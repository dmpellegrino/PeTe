import APSS_TheoremASharpnessQOne
import APSS_TheoremAFiniteComplete
import Mathlib.MeasureTheory.Integral.Average

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

def pittSignValue (x : Fin 3) : ℝ := if x=0 then 1 else -1

theorem pittSignValue_abs (x : Fin 3) : |pittSignValue x| = 1 := by
  by_cases h : x=0 <;> simp [pittSignValue,h]

theorem pittSignValue_mean :
    ∫ x, pittSignValue x ∂(sharpSparsePMF 1 (by norm_num) (by norm_num)).toMeasure = 0 := by
  rw [PMF.integral_eq_sum,Fin.sum_univ_three]
  simp only [sharpSparsePMF,PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (sharpSparseWeights_nonneg (by norm_num : (0:ℝ)≤1) (by norm_num) _),
    smul_eq_mul]
  have h : (2:Fin 3) ≠ 0 := by decide
  have hW : sharpSparseWeights 1 (2:Fin 3) = 0 := by change (1:ℝ)-1=0; ring
  simp [pittSignValue,h,hW]
  norm_num [sharpSparseWeights]

/-- Choose a deterministic sign matrix with the square-function scale, using
the verified upper bound of Theorem A rather than the external Bennett citation. -/
theorem pittSignMatrix_exists {p q : ℝ} (hq : 1 ≤ q) (hp : 2 < p) (hq2 : q < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ B : Fin n → Fin n → ℝ, (∀ i j, |B i j| = 1) ∧
        matrixOperator p q B ≤ C*(n:ℝ)^(1/2+1/q-1/p) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqp : q < p := hq2.trans hp
  have hr : 0 < absorptionExponent p q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let r := absorptionExponent p q
  have Hcommon : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      ∃ B : Fin n → Fin n → ℝ, (∀ i j, |B i j| = 1) ∧
        matrixOperator p q B ≤ C*(n:ℝ)^(1/2+1/q-1/p) := by
    by_cases hq1 : q = 1
    · subst q
      obtain ⟨C,hC,H⟩ := theoremA_qone (by linarith : 1<p)
      refine ⟨2*C,by positivity,?_⟩
      intro n hn
      let μ := sharpSparseProduct (Fin n × Fin n) 1 (by norm_num) (by norm_num)
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      let Z : Fin n → Fin n → ((Fin n × Fin n) → Fin 3) → ℝ := fun i j ω => pittSignValue (ω (i,j))
      let f := fun ω => matrixOperator p 1 (fun i j => Z i j ω)
      have hm : ∀ i j, Measurable (Z i j) := fun _ _ => Measurable.of_discrete
      have hi : ∀ i j, Integrable (fun ω => |Z i j ω|^r) μ := fun _ _ => sharp_integrable_finite _ _
      have hnrm : ∀ i j, (∫ ω, |Z i j ω|^r ∂μ) ≤ (1:ℝ)^r := by
        intro i j
        simp [Z,pittSignValue_abs]
      have hc : ∀ i j, (∫ ω, Z i j ω ∂μ) = 0 := by
        intro i j
        dsimp [Z,μ]
        rw [sharpSparseProduct_integral_eval _ _ _ (i,j) pittSignValue,pittSignValue_mean]
      have hind : iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ := by
        dsimp [Z,μ,sharpSparseProduct]
        exact iIndepFun_pi (fun _ => (Measurable.of_discrete : Measurable pittSignValue).aemeasurable)
      have Hup := H n n _ μ (sharpDense n) Z 1 (by norm_num) hm hind hi hnrm hc
      simp only [sharpDense,one_mul] at Hup
      change lpNorm f (ENNReal.ofReal r) μ ≤ _ at Hup
      have hD1 : matrixDOne p 1 (sharpDense n) ≤ (n:ℝ)^(1/2+1/1-1/p) := by
        unfold matrixDOne
        change matrixDualSup 1 p (sharpDense n) ≤ _
        convert sharpDense_dual (n := n) (by norm_num : (0:ℝ)<1) hp using 1
        congr 1 <;> ring
      have hD2 : matrixDualOne (p/(p-1)) (sharpDense n) ≤ (n:ℝ)^(1/2+1/1-1/p) := by
        rw [sharp_dense_one (div_pos hp0 (by linarith : 0<p-1))]
        congr 1
        field_simp <;> ring <;> rfl
      have Hf : lpNorm f (ENNReal.ofReal r) μ ≤ 2*C*(n:ℝ)^(1/2+1/1-1/p) := Hup.trans (by
        rw [mul_one]
        exact (mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) hC).trans_eq (by ring))
      obtain ⟨ω,hω⟩ := exists_le_integral (μ := μ) (f := fun ω => (f ω)^r) (sharp_integrable_finite _ _)
      have Hmean : f ω ≤ lpNorm f (ENNReal.ofReal r) μ := by
        rw [lpNorm_nonneg_power_integral μ f r hr Measurable.of_discrete.aestronglyMeasurable
          (fun ω => matrixOperator_nonneg hp0 (by norm_num) _)]
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg (matrixOperator_nonneg hp0 (by norm_num) _) _) hω
          (by positivity : 0 ≤ 1/r)
        rw [← Real.rpow_mul (matrixOperator_nonneg hp0 (by norm_num) _),
          mul_one_div_cancel hr.ne',Real.rpow_one] at hh
        exact hh
      exact ⟨fun i j => Z i j ω, fun i j => pittSignValue_abs _, Hmean.trans Hf⟩
    · have hq' : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      obtain ⟨C,hC,H⟩ := theoremA_finite_complete hq' hqp
      refine ⟨2*C,by positivity,?_⟩
      intro n hn
      let μ := sharpSparseProduct (Fin n × Fin n) 1 (by norm_num) (by norm_num)
      letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      let Z : Fin n → Fin n → ((Fin n × Fin n) → Fin 3) → ℝ := fun i j ω => pittSignValue (ω (i,j))
      let f := fun ω => matrixOperator p q (fun i j => Z i j ω)
      have hm : ∀ i j, Measurable (Z i j) := fun _ _ => Measurable.of_discrete
      have hi : ∀ i j, Integrable (fun ω => |Z i j ω|^r) μ := fun _ _ => sharp_integrable_finite _ _
      have hnrm : ∀ i j, (∫ ω, |Z i j ω|^r ∂μ) ≤ (1:ℝ)^r := by
        intro i j; simp [Z,pittSignValue_abs]
      have hc : ∀ i j, (∫ ω, Z i j ω ∂μ) = 0 := by
        intro i j; dsimp [Z,μ]
        rw [sharpSparseProduct_integral_eval _ _ _ (i,j) pittSignValue,pittSignValue_mean]
      have hind : iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ := by
        dsimp [Z,μ,sharpSparseProduct]
        exact iIndepFun_pi (fun _ => (Measurable.of_discrete : Measurable pittSignValue).aemeasurable)
      have Hup := H n n _ μ (sharpDense n) Z 1 (by norm_num) hm hind hi hnrm hc
      simp only [sharpDense,one_mul] at Hup
      change lpNorm f (ENNReal.ofReal r) μ ≤ _ at Hup
      have hD1 : matrixDOne p q (sharpDense n) ≤ (n:ℝ)^(1/2+1/q-1/p) := by
        unfold matrixDOne
        change matrixDualSup q p (sharpDense n) ≤ _
        convert sharpDense_dual (n := n) hq0 hp using 1
        congr 1 <;> ring
      have ht : 2 < q/(q-1) := (lt_div_iff₀ (by linarith : 0<q-1)).mpr (by linarith)
      have hD2 : matrixDualSup (p/(p-1)) (q/(q-1)) (sharpDense n) ≤ (n:ℝ)^(1/2+1/q-1/p) := by
        convert sharpDense_dual (n := n) (div_pos hp0 (by linarith : 0<p-1)) ht using 1
        congr 1
        field_simp <;> ring <;> rfl
      have Hf : lpNorm f (ENNReal.ofReal r) μ ≤ 2*C*(n:ℝ)^(1/2+1/q-1/p) := Hup.trans (by
        rw [mul_one]
        exact (mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) hC).trans_eq (by ring))
      obtain ⟨ω,hω⟩ := exists_le_integral (μ := μ) (f := fun ω => (f ω)^r) (sharp_integrable_finite _ _)
      have Hmean : f ω ≤ lpNorm f (ENNReal.ofReal r) μ := by
        rw [lpNorm_nonneg_power_integral μ f r hr Measurable.of_discrete.aestronglyMeasurable
          (fun ω => matrixOperator_nonneg hp0 hq0 _)]
        have hh := Real.rpow_le_rpow (Real.rpow_nonneg (matrixOperator_nonneg hp0 hq0 _) _) hω
          (by positivity : 0 ≤ 1/r)
        rw [← Real.rpow_mul (matrixOperator_nonneg hp0 hq0 _),
          mul_one_div_cancel hr.ne',Real.rpow_one] at hh
        exact hh
      exact ⟨fun i j => Z i j ω, fun i j => pittSignValue_abs _, Hmean.trans Hf⟩
  exact Hcommon

#print axioms pittSignValue_mean
#print axioms pittSignMatrix_exists
end
end APSS

import APSS_PittQOne
import APSS_TheoremAFiniteComplete
import APSS_PittExpectation

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Infinite upper estimation and actual matrix boundedness for every finite interior
exponent pair in the range of Theorem D. The constant is uniform over all probability
spaces, dimension and coefficient/multiplier matrices. -/
theorem pitt_probabilistic_all_interior {p q : ℝ} (hq : 1 < q) (hqp : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
      0 ≤ K → 0 ≤ S → infiniteMatrixBound A p q S →
      (∀ i j, Measurable (Z i j)) →
      iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
      (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
      (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
      (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
      (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p q ^ (absorptionExponent p q) ∂μ)
        ≤ ENNReal.ofReal ((C*K*S)^(absorptionExponent p q)) ∧
      (∀ᵐ ω ∂μ, ∃ T : ℝ, 0 ≤ T ∧ infiniteMatrixBound (fun i j => A i j*Z i j ω) p q T) := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 0 < absorptionExponent p q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  obtain ⟨C,hC,HF⟩ := theoremA_finite_complete hq hqp
  refine ⟨C*(2/khLower),mul_nonneg hC (div_nonneg (by norm_num) khLower_pos.le),?_⟩
  intro Ω _ μ _ A Z K S hK hS hA hm hind hi hZ hc
  have hM (i j : ℕ) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiM (i j : ℕ) : Integrable (fun ω => |A i j*Z i j ω|^(absorptionExponent p q)) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using
      (hi i j).const_mul (|A i j|^(absorptionExponent p q))
  apply pitt_infinite_moment_transfer μ _ hp0 hq.le hr (mul_nonneg (mul_nonneg (mul_nonneg hC (div_nonneg (by norm_num) khLower_pos.le)) hK) hS) hM hiM
  intro n hn
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B : Fin n → Fin n → ℝ := fun i j => A i j
  let Y : Fin n → Fin n → Ω → ℝ := fun i j => Z i j
  have hind' : iIndepFun (fun ij : Fin n × Fin n => Y ij.1 ij.2) μ := by
    exact hind.precomp (g := fun ij : Fin n × Fin n => ((ij.1:ℕ),(ij.2:ℕ)))
      (fun a b E => Prod.ext (Fin.ext (congrArg Prod.fst E)) (Fin.ext (congrArg Prod.snd E)))
  have HH := HF n n Ω μ B Y K hK (fun i j => hm i j) hind'
    (fun i j => hi i j) (fun i j => hZ i j) (fun i j => hc i j)
  refine HH.trans ?_
  have hBN : matrixOperator p q B ≤ S := (sectionOperator_bound_iff A hp0 hq0 hS).mpr hA n
  have HD := (pitt_Dsum_le_operator B hp hq).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBN (by norm_num)) khLower_pos.le)
  calc
    _ ≤ C*K*(2*S/khLower) := mul_le_mul_of_nonneg_left HD (mul_nonneg hC hK)
    _ = _ := by ring

/-- The q=1 endpoint with the same quantifier order for the constant. -/
theorem pitt_probabilistic_qone_uniform {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
      0 ≤ K → 0 ≤ S → infiniteMatrixBound A p 1 S →
      (∀ i j, Measurable (Z i j)) →
      iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
      (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p 1)) μ) →
      (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p 1) ∂μ) ≤ K^(absorptionExponent p 1)) →
      (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
      (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p 1 ^ (absorptionExponent p 1) ∂μ)
        ≤ ENNReal.ofReal ((C*K*S)^(absorptionExponent p 1)) ∧
      (∀ᵐ ω ∂μ, ∃ T : ℝ, 0 ≤ T ∧ infiniteMatrixBound (fun i j => A i j*Z i j ω) p 1 T) := by
  have hp0 : 0 < p := by linarith
  have hq0 : (0:ℝ) < 1 := by norm_num
  have hr : 0 < absorptionExponent p 1 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have H := theoremA_qone hp
  obtain ⟨C,hC,HF⟩ := H
  refine ⟨C*(2/khLower),mul_nonneg hC (div_nonneg (by norm_num) khLower_pos.le),?_⟩
  intro Ω _ μ _ A Z K S hK hS hA hm hind hi hZ hc
  have hM (i j : ℕ) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiM (i j : ℕ) : Integrable (fun ω => |A i j*Z i j ω|^(absorptionExponent p 1)) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using
      (hi i j).const_mul (|A i j|^(absorptionExponent p 1))
  apply pitt_infinite_moment_transfer μ _ hp0 (le_rfl : (1:ℝ) ≤ 1) hr (mul_nonneg (mul_nonneg (mul_nonneg hC (div_nonneg (by norm_num) khLower_pos.le)) hK) hS) hM hiM
  intro n hn
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let B : Fin n → Fin n → ℝ := fun i j => A i j
  let Y : Fin n → Fin n → Ω → ℝ := fun i j => Z i j
  have hind' : iIndepFun (fun ij : Fin n × Fin n => Y ij.1 ij.2) μ := by
    exact hind.precomp (g := fun ij : Fin n × Fin n => ((ij.1:ℕ),(ij.2:ℕ)))
      (fun a b E => Prod.ext (Fin.ext (congrArg Prod.fst E)) (Fin.ext (congrArg Prod.snd E)))
  have HH := HF n n Ω μ B Y K hK (fun i j => hm i j) hind'
    (fun i j => hi i j) (fun i j => hZ i j) (fun i j => hc i j)
  refine HH.trans ?_
  have hBN : matrixOperator p 1 B ≤ S := (sectionOperator_bound_iff A hp0 hq0 hS).mpr hA n
  have HD := (pitt_Dsum_qone_le_operator B hp).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBN (by norm_num)) khLower_pos.le)
  calc
    _ ≤ C*K*(2*S/khLower) := mul_le_mul_of_nonneg_left HD (mul_nonneg hC hK)
    _ = _ := by ring

/-- The full finite-exponent range of Theorem D: critical-power integral estimate
and actual almost-sure boundedness (including absolute convergence of every row).
This is the transfer part of the theorem; it does not assert compactness. -/
theorem pitt_probabilistic_all_finite {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
      0 ≤ K → 0 ≤ S → infiniteMatrixBound A p q S →
      (∀ i j, Measurable (Z i j)) →
      iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
      (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
      (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
      (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
      (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p q ^ (absorptionExponent p q) ∂μ)
        ≤ ENNReal.ofReal ((C*K*S)^(absorptionExponent p q)) ∧
      (∀ᵐ ω ∂μ, ∃ T : ℝ, 0 ≤ T ∧ infiniteMatrixBound (fun i j => A i j*Z i j ω) p q T) := by
  by_cases hq1 : q = 1
  · subst q
    exact pitt_probabilistic_qone_uniform hqp
  · exact pitt_probabilistic_all_interior (lt_of_le_of_ne hq (Ne.symm hq1)) hqp

/-- Full numerical bounds and almost sure matrix boundedness of Theorem D. -/
theorem pitt_probabilistic_norm_bounds {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
      0 ≤ K → 0 ≤ S → infiniteMatrixBound A p q S →
      (∀ i j, Measurable (Z i j)) →
      iIndepFun (fun ij : ℕ × ℕ => Z ij.1 ij.2) μ →
      (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
      (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
      (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
      (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p q ∂μ)
        ≤ (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p q ^ (absorptionExponent p q) ∂μ)^(1/(absorptionExponent p q)) ∧
      (∫⁻ ω, infiniteSectionNorm (fun i j => A i j*Z i j ω) p q ^ (absorptionExponent p q) ∂μ)^(1/(absorptionExponent p q))
        ≤ ENNReal.ofReal (C*K*S) ∧
      (∀ᵐ ω ∂μ, ∃ T : ℝ, 0 ≤ T ∧ infiniteMatrixBound (fun i j => A i j*Z i j ω) p q T) := by
  obtain ⟨C,hC,H⟩ := pitt_probabilistic_all_finite hq hqp
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ A Z K S hK hS hA hm hind hi hZ hc
  obtain ⟨hpow,hbound⟩ := H Ω μ A Z K S hK hS hA hm hind hi hZ hc
  have hr : 1 < absorptionExponent p q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hM := infiniteSectionNorm_measurable (fun i j ω => A i j*Z i j ω) hp0 hq0
    (fun i j => measurable_const.mul (hm i j))
  obtain ⟨hfirst,hroot⟩ := pitt_infinite_expectation_of_power_bound μ _ hr
    (mul_nonneg (mul_nonneg hC hK) hS) hM hpow
  exact ⟨hfirst,hroot,hbound⟩

#print axioms pitt_probabilistic_all_interior
#print axioms pitt_probabilistic_qone_uniform
#print axioms pitt_probabilistic_all_finite
#print axioms pitt_probabilistic_norm_bounds

end
end APSS

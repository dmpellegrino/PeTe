import APSS_PittFiniteComparison
import APSS_SectionEquality
import APSS_AbsorptionIntegral
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Uniform finite L^r estimates transfer to the actual infinite matrix,
including almost-sure absolute convergence and boundedness. -/
theorem pitt_infinite_moment_transfer {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : ℕ → ℕ → Ω → ℝ) {p q r C : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hr : 0 < r) (hC : 0 ≤ C)
    (hm : ∀ i j, Measurable (M i j))
    (hi : ∀ i j, Integrable (fun ω => |M i j ω|^r) μ)
    (hfinite : ∀ n : ℕ, 0 < n →
      lpNorm (fun ω => matrixOperator p q (fun (i j : Fin n) => M i j ω))
        (ENNReal.ofReal r) μ ≤ C) :
    (∫⁻ ω, infiniteSectionNorm (fun i j => M i j ω) p q ^ r ∂μ) ≤ ENNReal.ofReal (C^r) ∧
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => M i j ω) p q S) := by
  have hq0 : 0 < q := by linarith
  have H (n : ℕ) (hn : 0 < n) :
      (∫⁻ ω, ENNReal.ofReal ((matrixOperator p q (fun (i j : Fin n) => M i j ω))^r) ∂μ)
        ≤ ENNReal.ofReal (C^r) := by
    let Z := fun ω => matrixOperator p q (fun (i j : Fin n) => M i j ω)
    have hZ := matrixOperator_measurable hp hq0 (fun (i j : Fin n) => M i j) (fun i j => hm i j)
    have hI := matrixOperator_moment_integrable hp hq hr μ (fun (i j : Fin n) => M i j)
      (fun i j => hm i j) (fun i j => hi i j)
    have h0 (ω : Ω) : 0 ≤ Z ω := matrixOperator_nonneg hp hq0 _
    have hb := hfinite n hn
    change lpNorm Z (ENNReal.ofReal r) μ ≤ C at hb
    rw [lpNorm_nonneg_power_integral μ Z r hr hZ.aestronglyMeasurable h0] at hb
    have H' := Real.rpow_le_rpow (Real.rpow_nonneg
        (integral_nonneg (fun ω => Real.rpow_nonneg (h0 ω) r)) _) hb hr.le
    rw [← Real.rpow_mul (integral_nonneg (fun ω => Real.rpow_nonneg (h0 ω) r)),
      one_div_mul_cancel hr.ne',Real.rpow_one] at H'
    change (∫⁻ ω, ENNReal.ofReal ((Z ω)^r) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun ω => Real.rpow_nonneg (h0 ω) r))]
    exact ENNReal.ofReal_le_ofReal H'
  have hAll (n : ℕ) :
      (∫⁻ ω, ENNReal.ofReal ((matrixOperator p q (fun (i j : Fin n) => M i j ω))^r) ∂μ)
        ≤ ENNReal.ofReal (C^r) := by
    apply le_trans _ (H (n+1) (Nat.succ_pos _))
    apply lintegral_mono
    intro ω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (matrixOperator_nonneg hp hq0 _)
      (sectionOperator_monotone (fun i j => M i j ω) hp hq0 (Nat.le_succ n)) hr.le)
  obtain ⟨h1,h2⟩ := infiniteSectionNorm_moment μ M hp hq0 hr hm hAll
  exact ⟨h1,h2 ENNReal.ofReal_lt_top⟩

/-- The infinite critical moment and boundedness conclusions of probabilistic
Pitt for the two completed interior regimes. -/
theorem pitt_probabilistic_closed_regions {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p q : ℝ} (hq : 1 < q) (hqp : q < p) (hreg : p ≤ 2 ∨ 2 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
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
  have H := hreg.elim (fun h => theoremA_small_p hq hqp h) (fun h => theoremA_large_q hqp h)
  obtain ⟨C,hC,HF⟩ := H
  refine ⟨C*(2/khLower),mul_nonneg hC (div_nonneg (by norm_num) khLower_pos.le),?_⟩
  intro A Z K S hK hS hA hm hind hi hZ hc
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

#print axioms pitt_infinite_moment_transfer
#print axioms pitt_probabilistic_closed_regions
end
end APSS

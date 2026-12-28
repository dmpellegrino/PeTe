import APSS_ProbabilisticPittInterior
import APSS_MassDuality
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem pitt_qone_transpose_power {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 1 < p) (y : Fin m → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    (∑ j, |∑ i, A i j*y i|^(p/(p-1))) ≤ (matrixOperator p 1 A)^(p/(p-1)) := by
  let t := p/(p-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  let z : Fin n → ℝ := fun j => ∑ i, A i j*y i
  obtain ⟨x,hx,he⟩ := finite_power_dual_attains z hpt.symm
  have H : (∑ j, z j*x j) ≤ matrixOperator p 1 A := by
    have E : (∑ j, z j*x j) = ∑ i, (∑ j, A i j*x j)*y i := by
      dsimp [z]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [E]
    calc
      _ ≤ ∑ i, |∑ j, A i j*x j| := Finset.sum_le_sum (fun i _ => by
        calc
          _ ≤ |(∑ j, A i j*x j)*y i| := le_abs_self _
          _ ≤ _ := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hy i))
      _ ≤ _ := by
        have H' := le_csSup (matrixPowerSup_bdd hpt.left_pos (by norm_num : (0:ℝ) ≤ 1) A)
          (Set.mem_range.mpr ⟨⟨x,hx⟩,rfl⟩)
        change (∑ i, matrixRowPower 1 (A i) x) ≤ matrixPowerSup p 1 A at H'
        rw [←matrixOperator_pow hpt.left_pos (by norm_num : (0:ℝ) < 1)] at H'
        simpa [matrixRowPower] using H'
  rw [he] at H
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ ∑ j, |z j|^t) _) H hpt.right_pos.le
  rw [← Real.rpow_mul (by positivity : 0 ≤ ∑ j, |z j|^t),one_div_mul_cancel hpt.right_pos.ne',Real.rpow_one] at HH
  exact HH

theorem pitt_DualOne_le_operator {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 1 < p) :
    matrixDualOne (p/(p-1)) A ≤ matrixOperator p 1 A/khLower := by
  let t := p/(p-1)
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hM := matrixOperator_nonneg hpt.left_pos (by norm_num : (0:ℝ) < 1) A
  have H := square_comparison_infty_p (fun j i => A i j) t (matrixOperator p 1 A)
    hpt.symm.lt.le hM (fun y hy => pitt_qone_transpose_power A hp y hy)
    (fun _ => 1) (fun _ => by norm_num)
  have H' := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ j, (∑ i, (A i j*(1:ℝ))^2)^(t/2))
    H (by positivity : 0 ≤ 1/t)
  rw [←Real.rpow_mul (div_nonneg hM khLower_pos.le),mul_one_div_cancel hpt.right_pos.ne',Real.rpow_one] at H'
  simpa [matrixDualOne,matrixDualTest,t] using H'

theorem pitt_Dsum_qone_le_operator {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p : ℝ} (hp : 1 < p) :
    matrixDOne p 1 A + matrixDualOne (p/(p-1)) A ≤ 2*matrixOperator p 1 A/khLower := by
  have H := pitt_grid_le_operator A (by linarith : 0 < p) (le_rfl : (1:ℝ) ≤ 1)
  have H' := pitt_DualOne_le_operator A hp
  rw [pitt_DOne_grid_eq, mul_div_assoc]
  linarith

/-- The infinite critical moment and boundedness conclusions of probabilistic
Pitt for the endpoint q=1. -/
theorem pitt_probabilistic_qone {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Ω → ℝ) (K S : ℝ),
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
  intro A Z K S hK hS hA hm hind hi hZ hc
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

#print axioms pitt_probabilistic_qone
#print axioms pitt_qone_transpose_power
#print axioms pitt_DualOne_le_operator
#print axioms pitt_Dsum_qone_le_operator
end
end APSS

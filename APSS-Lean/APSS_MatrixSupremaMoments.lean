module
public import APSS_MatrixSuprema

public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS

theorem matrix_sum_power_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (q : ℝ)
    (hq : 1 ≤ q) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ s, (a i)^q) ≤ (∑ i ∈ s, a i)^q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add (le_refl ((a i)^q)) ih).trans
      (Real.add_rpow_le_rpow_add (ha i) (Finset.sum_nonneg fun j _ => ha j) hq)

theorem matrix_row_abs_bound {n : ℕ} {p : ℝ} (hp : 0 < p)
    (v : Fin n → ℝ) (x : MatrixTestBall n p) :
    |∑ j, v j * x.val j| ≤ ∑ j, |v j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (matrixTest_abs_le_one hp x j)

theorem matrixPowerSup_le_entryPower {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (V : Fin m → Fin n → ℝ) :
    matrixPowerSup p q V ≤ (∑ i, ∑ j, |V i j|)^q := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixPowerSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  calc
    _ ≤ ∑ i, (∑ j, |V i j|)^q := Finset.sum_le_sum fun i _ =>
      Real.rpow_le_rpow (abs_nonneg _) (matrix_row_abs_bound hp (V i) x) (by linarith)
    _ ≤ _ := matrix_sum_power_le Finset.univ _ q hq
      (fun i => Finset.sum_nonneg fun j _ => abs_nonneg _)

theorem matrixOperator_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (V : Fin m → Fin n → ℝ) : 0 ≤ matrixOperator p q V :=
  Real.rpow_nonneg (matrixPowerSup_nonneg hp hq V) _

theorem matrixOperator_le_entrySum {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 1 ≤ q)
    (V : Fin m → Fin n → ℝ) : matrixOperator p q V ≤ ∑ i, ∑ j, |V i j| := by
  have hq0 : 0 < q := by linarith
  have H := Real.rpow_le_rpow (matrixPowerSup_nonneg hp hq0 V)
    (matrixPowerSup_le_entryPower hp hq V) (show 0 ≤ 1/q by positivity)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg (V i j)), mul_one_div_cancel hq0.ne', Real.rpow_one] at H
  exact H

theorem measurable_random_matrix {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => fun i j => X i j ω) :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr (hX i)

theorem matrix_entrySum_memLp {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^r) μ) :
    MemLp (fun ω => ∑ i, ∑ j, |X i j ω|) (ENNReal.ofReal r) μ := by
  apply memLp_finsetSum
  intro i _
  apply memLp_finsetSum
  intro j _
  exact memLp_of_nonneg_power_integrable μ (fun ω => |X i j ω|) r hr
    (continuous_abs.measurable.comp (hX i j)) (fun _ => abs_nonneg _) (hi i j)

theorem matrixOperator_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => matrixOperator p q (fun i j => X i j ω)) :=
  (matrixOperator_continuous hp hq).measurable.comp (measurable_random_matrix X hX)

theorem matrixOperator_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q r : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hr : 0 < r)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^r) μ) :
    Integrable (fun ω => (matrixOperator p q (fun i j => X i j ω))^r) μ := by
  have hq0 : 0 < q := by linarith
  have hm := matrixOperator_measurable hp hq0 X hX
  have HL := (matrix_entrySum_memLp μ X r hr hX hi).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixOperator_nonneg hp hq0 _)]
      exact matrixOperator_le_entrySum hp hq _)
  have H := HL.integrable_norm_rpow (by simp [hr]) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (matrixOperator_nonneg hp hq0 _)] using H

theorem matrixSignedSup_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ)
    (σ : Fin m → Bool) :
    Integrable (fun ω => (matrixSignedSup p q (fun i j => X i j ω) σ)^h) μ := by
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  have hm := (matrixSignedSup_continuous hp hq0.le σ).measurable.comp
    (measurable_random_matrix X hX)
  have H := matrixOperator_moment_integrable hp hq (show 0 < h*q by positivity) μ X hX hi
  refine H.mono' (hm.pow measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (matrixSignedSup_nonneg hp hq0 _ σ) _)]
  have Hb := Real.rpow_le_rpow (matrixSignedSup_nonneg hp hq0 (fun i j => X i j ω) σ)
    (matrixSignedSup_le_powerSup hp hq0 (fun i j => X i j ω) σ) hh0.le
  rw [← matrixOperator_pow hp hq0, ← Real.rpow_mul (matrixOperator_nonneg hp hq0 _),
    mul_comm q h] at Hb
  exact Hb

theorem matrixRadMoment_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Integrable (fun ω => (matrixRadMoment p q h (fun i j => X i j ω))^h) μ := by
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  simp_rw [matrixRadMoment_pow hp hq0 hh0]
  exact (integrable_finsetSum _ fun σ _ =>
    matrixSignedSup_moment_integrable hp hq hh μ X hX hi σ).div_const _

#print axioms matrix_sum_power_le
#print axioms matrix_row_abs_bound
#print axioms matrixPowerSup_le_entryPower
#print axioms matrixOperator_nonneg
#print axioms matrixOperator_le_entrySum
#print axioms measurable_random_matrix
#print axioms matrix_entrySum_memLp
#print axioms matrixOperator_measurable
#print axioms matrixOperator_moment_integrable
#print axioms matrixSignedSup_moment_integrable
#print axioms matrixRadMoment_moment_integrable
end APSS

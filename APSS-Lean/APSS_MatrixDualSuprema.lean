module
public import APSS_MatrixSupremaMoments
public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS
set_option maxHeartbeats 800000

/-- The expression used in the dual square-function estimate. -/
@[expose] noncomputable def matrixDualTest {m n : ℕ} (s : ℝ)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  (∑ j, (∑ i, (b i * V i j)^2)^(s/2))^(1/s)

theorem matrixDualTest_continuous {m n : ℕ} {s : ℝ} (hs : 0 < s) :
    Continuous (fun z : (Fin m → Fin n → ℝ) × (Fin m → ℝ) =>
      matrixDualTest s z.1 z.2) := by
  unfold matrixDualTest
  apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
  apply continuous_finsetSum
  intro j _
  apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
  apply continuous_finsetSum
  intro i _
  exact (((continuous_apply i).comp continuous_snd).mul
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).pow 2

theorem matrixDualTest_nonneg {m n : ℕ} (s : ℝ)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) : 0 ≤ matrixDualTest s V b := by
  unfold matrixDualTest
  positivity

theorem matrixDualTest_le_entrySum {m n : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    matrixDualTest s V b ≤ ∑ j, ∑ i, |V i j| := by
  have hs0 : 0 < s := by linarith
  have hcol (j : Fin n) : (∑ i, (b i * V i j)^2) ≤ (∑ i, |V i j|)^2 := by
    have H := matrix_sum_power_le Finset.univ (fun i : Fin m => |V i j|) 2 (by norm_num)
      (fun i => abs_nonneg _)
    simp only [Real.rpow_two, sq_abs] at H
    refine (Finset.sum_le_sum fun i _ => ?_).trans H
    have hh : |b i * V i j| ≤ |V i j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb i)
    exact sq_le_sq.mpr hh
  have hsum : (∑ j, (∑ i, (b i * V i j)^2)^(s/2)) ≤ (∑ j, ∑ i, |V i j|)^s := by
    calc
      _ ≤ ∑ j, (∑ i, |V i j|)^s := by
        apply Finset.sum_le_sum
        intro j _
        have H := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => sq_nonneg (b i * V i j))
          (hcol j) (show 0 ≤ s/2 by positivity)
        rw [← Real.rpow_two (∑ i, |V i j|), ← Real.rpow_mul (Finset.sum_nonneg fun i _ => abs_nonneg _),
          show (2:ℝ)*(s/2)=s by ring] at H
        exact H
      _ ≤ _ := matrix_sum_power_le Finset.univ (fun j => ∑ i, |V i j|) s hs
        (fun j => Finset.sum_nonneg fun i _ => abs_nonneg _)
  unfold matrixDualTest
  have H := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg (b i * V i j)) _) hsum
    (show 0 ≤ 1/s by positivity)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _),
    mul_one_div_cancel hs0.ne', Real.rpow_one] at H
  exact H

/-- D₂ for finite conjugate exponent t. -/
@[expose] noncomputable def matrixDualSup {m n : ℕ} (s t : ℝ)
    (V : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun b : MatrixTestBall m t => matrixDualTest s V b.val)

theorem matrixDualSup_continuous {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Continuous (matrixDualSup (m := m) (n := n) s t) := by
  letI : CompactSpace (MatrixTestBall m t) :=
    isCompact_iff_compactSpace.mp (power_ball_compact m t ht)
  unfold matrixDualSup
  refine matrix_continuous_testSup (fun (V : Fin m → Fin n → ℝ) (b : MatrixTestBall m t) => matrixDualTest s V b.val) ?_
  change Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall m t =>
    matrixDualTest s z.1 z.2.val)
  have H : Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall m t =>
      (z.1,z.2.val)) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have HH := (matrixDualTest_continuous (m := m) (n := n) hs).comp H
  simpa only [Function.comp_def] using HH

theorem matrixDualSup_bdd {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun b : MatrixTestBall m t => matrixDualTest s V b.val) := by
  letI : CompactSpace (MatrixTestBall m t) :=
    isCompact_iff_compactSpace.mp (power_ball_compact m t ht)
  refine matrix_testSup_bdd (fun b : MatrixTestBall m t => matrixDualTest s V b.val) ?_
  have H : Continuous (fun b : MatrixTestBall m t => (V,b.val)) :=
    continuous_const.prodMk continuous_subtype_val
  have HH := (matrixDualTest_continuous (m := m) (n := n) hs).comp H
  simpa only [Function.comp_def] using HH

theorem matrixDualSup_nonneg {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : Fin m → Fin n → ℝ) : 0 ≤ matrixDualSup s t V := by
  unfold matrixDualSup
  exact (matrixDualTest_nonneg s V _).trans
    (le_csSup (matrixDualSup_bdd hs ht V) (Set.mem_range_self (matrixTestZero m t ht)))

theorem matrixDualSup_le_entrySum {m n : ℕ} {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t)
    (V : Fin m → Fin n → ℝ) : matrixDualSup s t V ≤ ∑ i, ∑ j, |V i j| := by
  letI : Nonempty (MatrixTestBall m t) := ⟨matrixTestZero m t ht⟩
  unfold matrixDualSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨b,rfl⟩
  rw [Finset.sum_comm]
  exact matrixDualTest_le_entrySum hs V b.val (matrixTest_abs_le_one ht b)

theorem matrixDualSup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => matrixDualSup s t (fun i j => X i j ω)) :=
  (matrixDualSup_continuous hs ht).measurable.comp (measurable_random_matrix X hX)

theorem matrixDualSup_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {s t r : ℝ} (hs : 1 ≤ s) (ht : 0 < t) (hr : 0 < r)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^r) μ) :
    Integrable (fun ω => (matrixDualSup s t (fun i j => X i j ω))^r) μ := by
  have hs0 : 0 < s := by linarith
  have hm := matrixDualSup_measurable hs0 ht X hX
  have HL := (matrix_entrySum_memLp μ X r hr hX hi).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixDualSup_nonneg hs0 ht _)]
      exact matrixDualSup_le_entrySum hs ht _)
  have H := HL.integrable_norm_rpow (by simp [hr]) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (matrixDualSup_nonneg hs0 ht _)] using H

#print axioms matrixDualTest_continuous
#print axioms matrixDualTest_nonneg
#print axioms matrixDualTest_le_entrySum
#print axioms matrixDualSup_continuous
#print axioms matrixDualSup_bdd
#print axioms matrixDualSup_nonneg
#print axioms matrixDualSup_le_entrySum
#print axioms matrixDualSup_measurable
#print axioms matrixDualSup_moment_integrable
end APSS

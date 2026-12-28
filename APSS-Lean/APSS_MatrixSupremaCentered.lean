module
public import APSS_MatrixSupremaPairMoments

public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
set_option maxHeartbeats 600000

@[expose] noncomputable def matrixTotalTest {m n : ℕ} (q : ℝ)
    (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, matrixRowPower q (V i) x

theorem matrixTotalTest_nonneg {m n : ℕ} (q : ℝ)
    (V : Fin m → Fin n → ℝ) (x : Fin n → ℝ) : 0 ≤ matrixTotalTest q V x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _

theorem matrixTotalTest_continuous {m n : ℕ} {q : ℝ} (hq : 0 ≤ q) :
    Continuous (fun z : (Fin m → Fin n → ℝ) × (Fin n → ℝ) =>
      matrixTotalTest q z.1 z.2) := by
  unfold matrixTotalTest
  apply continuous_finsetSum
  intro i _
  exact (matrixRowPower_continuous (n := n) hq).comp
    (show Continuous (fun z : (Fin m → Fin n → ℝ) × (Fin n → ℝ) =>
      (z.1 i,z.2)) from ((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

theorem matrixTotalTest_le {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (V : Fin m → Fin n → ℝ) (x : MatrixTestBall n p) :
    matrixTotalTest q V x.val ≤ matrixPowerSup p q V :=
  le_csSup (matrixPowerSup_bdd hp hq V) (Set.mem_range_self x)

theorem matrixPowerSup_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Integrable (fun ω => matrixPowerSup p q (fun i j => X i j ω)) μ := by
  have hq0 : 0 < q := by linarith
  let Z : Ω → ℝ := fun ω => matrixOperator p q (fun i j => X i j ω)
  have hZ0 (ω : Ω) : 0 ≤ Z ω := matrixOperator_nonneg hp hq0 _
  have H := matrixOperator_moment_integrable hp hq (show 0 < h*q by positivity) μ X hX hi
  have H' : Integrable (fun ω => ‖Z ω‖^(h*q)) μ := by
    simpa only [Real.norm_of_nonneg (hZ0 _)] using H
  have H'' := integrable_norm_rpow_of_le
    (matrixOperator_measurable hp hq0 X hX).aestronglyMeasurable hq0.le
    (show 0 ≤ h*q by positivity) (show q ≤ h*q by nlinarith) H'
  simpa only [Real.norm_of_nonneg (hZ0 _), Z, matrixOperator_pow hp hq0] using H''

theorem matrixTotalTest_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) (x : MatrixTestBall n p) :
    Integrable (fun ω => matrixTotalTest q (fun i j => X i j ω) x.val) μ := by
  have hq0 : 0 ≤ q := by linarith
  have hm : Measurable (fun ω => matrixTotalTest q (fun i j => X i j ω) x.val) := by
    unfold matrixTotalTest matrixRowPower
    apply Finset.measurable_sum
    intro i _
    have H : Measurable (fun ω => ∑ j, X i j ω * x.val j) :=
      Finset.measurable_sum _ fun j _ => (hX i j).mul_const (x.val j)
    exact (continuous_abs.measurable.comp H).pow measurable_const
  have hb : ∀ᵐ ω ∂μ, ‖matrixTotalTest q (fun i j => X i j ω) x.val‖ ≤
      matrixPowerSup p q (fun i j => X i j ω) :=
    Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixTotalTest_nonneg q _ _)]
      exact matrixTotalTest_le hp hq0 _ x
  exact Integrable.mono' (matrixPowerSup_integrable hp hq hh μ X hX hi)
    hm.aestronglyMeasurable hb

theorem matrixTestExpectation_continuous {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Continuous (fun x : MatrixTestBall n p =>
      ∫ ω, matrixTotalTest q (fun i j => X i j ω) x.val ∂μ) := by
  have hq0 : 0 ≤ q := by linarith
  apply continuous_of_dominated
    (F := fun (x : MatrixTestBall n p) ω => matrixTotalTest q (fun i j => X i j ω) x.val)
    (bound := fun ω => matrixPowerSup p q (fun i j => X i j ω))
  · exact fun x => (matrixTotalTest_integrable hp hq hh μ X hX hi x).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixTotalTest_nonneg q _ _)]
      exact matrixTotalTest_le hp hq0 _ x
  · exact matrixPowerSup_integrable hp hq hh μ X hX hi
  · apply Filter.Eventually.of_forall
    intro ω
    exact (matrixTotalTest_continuous (m := m) (n := n) hq0).comp
      (show Continuous (fun x : MatrixTestBall n p =>
        ((fun i j => X i j ω),x.val)) from continuous_const.prodMk continuous_subtype_val)

@[expose] noncomputable def matrixCenteredSup {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (p q : ℝ) (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  sSup (Set.range fun x : MatrixTestBall n p =>
    matrixTotalTest q (fun i j => X i j ω) x.val -
      ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ)

theorem matrixCenteredSup_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Measurable (matrixCenteredSup p q μ X) := by
  letI : CompactSpace (MatrixTestBall n p) :=
    isCompact_iff_compactSpace.mp (power_ball_compact n p hp)
  have hq0 : 0 ≤ q := by linarith
  let f : (Fin m → Fin n → ℝ) → MatrixTestBall n p → ℝ := fun V x =>
    matrixTotalTest q V x.val - ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ
  have hmap : Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall n p => (z.1,z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hleft := (matrixTotalTest_continuous (m := m) (n := n) hq0).comp hmap
  have hright : Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixTestBall n p =>
      ∫ η, matrixTotalTest q (fun i j => X i j η) z.2.val ∂μ) :=
    (matrixTestExpectation_continuous hp hq hh μ X hX hi).comp continuous_snd
  have hf : Continuous (Function.uncurry f) := hleft.sub hright
  exact (matrix_continuous_testSup f hf).measurable.comp (measurable_random_matrix X hX)

#print axioms matrixTotalTest
#print axioms matrixTotalTest_nonneg
#print axioms matrixTotalTest_continuous
#print axioms matrixTotalTest_le
#print axioms matrixPowerSup_integrable
#print axioms matrixTotalTest_integrable
#print axioms matrixTestExpectation_continuous
#print axioms matrixCenteredSup
#print axioms matrixCenteredSup_measurable
end APSS

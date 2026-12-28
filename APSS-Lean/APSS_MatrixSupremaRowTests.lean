module
public import APSS_MatrixSupremaCentered

public section
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace APSS

theorem matrixRowTest_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (q : ℝ) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (i : Fin m) (x : Fin n → ℝ) :
    Measurable (fun ω => matrixRowPower q (fun j => X i j ω) x) := by
  unfold matrixRowPower
  have H : Measurable (fun ω => ∑ j, X i j ω * x j) :=
    Finset.measurable_sum _ fun j _ => (hX i j).mul_const (x j)
  exact (continuous_abs.measurable.comp H).pow measurable_const

theorem matrixRowTest_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ)
    (i : Fin m) (x : MatrixTestBall n p) :
    Integrable (fun ω => matrixRowPower q (fun j => X i j ω) x.val) μ := by
  have H := matrixTotalTest_integrable hp hq hh μ X hX hi x
  have hm := matrixRowTest_measurable q X hX i x.val
  have hb : ∀ᵐ ω ∂μ, ‖matrixRowPower q (fun j => X i j ω) x.val‖ ≤
      matrixTotalTest q (fun i j => X i j ω) x.val :=
    Filter.Eventually.of_forall fun ω => by
      unfold matrixTotalTest matrixRowPower
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Finset.single_le_sum (f := fun k : Fin m => |∑ j, X k j ω * x.val j|^q)
        (fun k _ => Real.rpow_nonneg (abs_nonneg _) q)
        (Finset.mem_univ i)
  exact H.mono' hm.aestronglyMeasurable hb

/-- The centered supremum using the expectation of the sum is exactly
the sum of individually centered tests from the specification. -/
theorem matrixCenteredSup_eq_rowwise {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) (ω : Ω) :
    matrixCenteredSup p q μ X ω = sSup (Set.range fun x : MatrixTestBall n p =>
      ∑ i, (matrixRowPower q (fun j => X i j ω) x.val -
        ∫ η, matrixRowPower q (fun j => X i j η) x.val ∂μ)) := by
  unfold matrixCenteredSup matrixTotalTest
  apply congrArg (fun f : MatrixTestBall n p → ℝ => sSup (Set.range f))
  funext x
  rw [Finset.sum_sub_distrib, integral_finsetSum _ (fun i _ =>
    matrixRowTest_integrable hp hq hh μ X hX hi i x)]

#print axioms matrixRowTest_measurable
#print axioms matrixRowTest_integrable
#print axioms matrixCenteredSup_eq_rowwise
end APSS

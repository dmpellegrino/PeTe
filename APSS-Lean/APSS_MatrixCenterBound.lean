module
public import APSS_MatrixDualSuprema
public import APSS_MatrixSupremaRowTests
public import APSS_MatrixSupremaSymmetrization
public import APSS_IndependentRow
public import APSS_SymmetrizationAssembly
public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

theorem matrixDualTest_pow {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) :
    (matrixDualTest s V b)^s = ∑ j, (∑ i, (b i * V i j)^2)^(s/2) := by
  unfold matrixDualTest
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]

/-- D₁ is the dual square function for the transposed matrix. -/
@[expose] noncomputable def matrixDOne {m n : ℕ} (p q : ℝ)
    (A : Fin m → Fin n → ℝ) : ℝ :=
  matrixDualSup q p (fun j i => A i j)

theorem matrixDOne_nonneg {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Fin m → Fin n → ℝ) : 0 ≤ matrixDOne p q A :=
  matrixDualSup_nonneg hq hp _

theorem matrix_mean_test_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hq2 : q ≤ 2) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ)
    (hX2 : ∀ i j, MemLp (X i j) 2 μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2)
    (x : MatrixTestBall n p) :
    (∫ ω, matrixTotalTest q (fun i j => X i j ω) x.val ∂μ) ≤ (matrixDOne p q A)^q := by
  have hq0 : 0 < q := by linarith
  have hrow (i : Fin m) : iIndepFun (X i) μ :=
    iIndepFun.precomp (g := fun j : Fin n => (i,j))
      (fun a b e => congrArg Prod.snd e) hind
  calc
    _ = ∑ i, ∫ ω, matrixRowPower q (fun j => X i j ω) x.val ∂μ := by
      unfold matrixTotalTest
      rw [integral_finsetSum _ (fun i _ => matrixRowTest_integrable hp hq hh μ X hX hi i x)]
    _ ≤ ∑ i, (∑ j, (A i j)^2*(x.val j)^2)^(q/2) :=
      Finset.sum_le_sum fun i _ => by
        simpa only [matrixRowPower, mul_comm (X i _ _) (x.val _)] using
          independent_row_power_estimate μ (X i) x.val (A i)
            (hX2 i) (hrow i) (hcenter i) (hvar i) q hq0 hq2
    _ = (matrixDualTest q (fun j i => A i j) x.val)^q := by
      rw [matrixDualTest_pow hq0]
      simp_rw [mul_pow, mul_comm ((x.val _)^2)]
    _ ≤ _ := by
      apply Real.rpow_le_rpow (matrixDualTest_nonneg q _ _) _ hq0.le
      exact le_csSup (matrixDualSup_bdd hq0 hp _) (Set.mem_range_self x)

theorem matrix_center_pointwise {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hq2 : q ≤ 2) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ)
    (hX2 : ∀ i j, MemLp (X i j) 2 μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) (ω : Ω) :
    (matrixOperator p q (fun i j => X i j ω))^q ≤
      (matrixDOne p q A)^q + matrixCenteredSup p q μ X ω := by
  have hq0 : 0 < q := by linarith
  rw [matrixOperator_pow hp hq0]
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixPowerSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have H := matrix_mean_test_le hp hq hq2 hh μ X A hX hind hi hX2 hcenter hvar x
  have H' := le_csSup (matrixCenteredSup_bdd hp hq0.le μ X ω)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      matrixTotalTest q (fun i j => X i j ω) x.val -
        ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ) x)
  change matrixTotalTest q (fun i j => X i j ω) x.val ≤ _
  change _ ≤ matrixCenteredSup p q μ X ω at H'
  linarith

theorem matrix_center_norm {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hq2 : q ≤ 2) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ)
    (hX2 : ∀ i j, MemLp (X i j) 2 μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) :
    (lpNorm (fun ω => matrixOperator p q (fun i j => X i j ω)) (ENNReal.ofReal (h*q)) μ)^q ≤
      (matrixDOne p q A)^q +
        2*lpNorm (fun ω => matrixRadMoment p q h (fun i j => X i j ω)) (ENNReal.ofReal h) μ := by
  have hq0 : 0 < q := by linarith
  apply symmetrized_operator_bound μ _ (matrixCenteredSup p q μ X) _ h q
    (matrixDOne p q A) hh hq0 (matrixDOne_nonneg hp hq0 A)
    (matrixOperator_measurable hp hq0 X hX) (fun _ => matrixOperator_nonneg hp hq0 _)
    (matrixCenteredSup_nonneg hp hq0 μ X)
  · exact memLp_of_nonneg_power_integrable μ _ h (by linarith)
      (matrixCenteredSup_measurable hp hq hh μ X hX hi)
      (matrixCenteredSup_nonneg hp hq0 μ X)
      (matrixCenteredSup_moment_integrable hp hq hh μ X hX hi)
  · exact matrix_center_pointwise hp hq hq2 hh μ X A hX hind hi hX2 hcenter hvar
  · exact matrix_symmetrization_norm hp hq hh μ X hX hind hi

#print axioms matrixDualTest_pow
#print axioms matrixDOne_nonneg
#print axioms matrix_mean_test_le
#print axioms matrix_center_pointwise
#print axioms matrix_center_norm
end APSS

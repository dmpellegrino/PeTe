module
public import APSS_MatrixSupremaCentered
public import APSS_MatrixSupremaSignedAssembly
import all APSS_MatrixSupremaSignedAssembly
import all APSS_MatrixSuprema

public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
set_option maxHeartbeats 2000000

theorem matrixCenteredSup_bdd {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (ω : Ω) :
    BddAbove (Set.range fun x : MatrixTestBall n p =>
      matrixTotalTest q (fun i j => X i j ω) x.val -
        ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ) := by
  refine ⟨matrixPowerSup p q (fun i j => X i j ω), ?_⟩
  rintro _ ⟨x,rfl⟩
  have hE : 0 ≤ ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ :=
    integral_nonneg fun η => matrixTotalTest_nonneg q _ _
  exact (sub_le_self _ hE).trans (matrixTotalTest_le hp hq _ x)

theorem matrixCenteredSup_nonneg {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (ω : Ω) :
    0 ≤ matrixCenteredSup p q μ X ω := by
  have H := le_csSup (matrixCenteredSup_bdd hp hq.le μ X ω)
    (Set.mem_range_self (f := fun x : MatrixTestBall n p =>
      matrixTotalTest q (fun i j => X i j ω) x.val -
        ∫ η, matrixTotalTest q (fun i j => X i j η) x.val ∂μ)
      (matrixTestZero n p hp))
  simpa [matrixCenteredSup, matrixTotalTest, matrixTestZero, matrixRowPower,
    Real.zero_rpow hq.ne'] using H

theorem matrixCenteredSup_le {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ) (ω : Ω) :
    matrixCenteredSup p q μ X ω ≤ matrixPowerSup p q (fun i j => X i j ω) := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixCenteredSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  exact (sub_le_self _ (integral_nonneg fun η => matrixTotalTest_nonneg q _ _)).trans
    (matrixTotalTest_le hp hq _ x)

theorem matrixCenteredSup_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    Integrable (fun ω => (matrixCenteredSup p q μ X ω)^h) μ := by
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  have H := matrixOperator_moment_integrable hp hq (show 0 < h*q by positivity) μ X hX hi
  refine H.mono' ((matrixCenteredSup_measurable hp hq hh μ X hX hi).pow
    measurable_const).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (matrixCenteredSup_nonneg hp hq0 μ X ω) _)]
  have Hb := Real.rpow_le_rpow (matrixCenteredSup_nonneg hp hq0 μ X ω)
    (matrixCenteredSup_le hp hq0.le μ X ω) hh0.le
  rw [← matrixOperator_pow hp hq0, ← Real.rpow_mul (matrixOperator_nonneg hp hq0 _),
    mul_comm q h] at Hb
  exact Hb

theorem matrixTotalTest_diff_le_copySup {Ω : Type*} {m n : ℕ}
    {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (X : Fin m → Fin n → Ω → ℝ)
    (x : MatrixTestBall n p) (ω η : Ω) :
    matrixTotalTest q (fun i j => X i j ω) x.val -
      matrixTotalTest q (fun i j => X i j η) x.val ≤ matrixCopySup p q X (ω,η) := by
  have H := le_csSup (matrixPairSup_bdd hp hq (fun _ => 1)
    (fun i => (fun j => X i j ω, fun j => X i j η))) (Set.mem_range_self x)
  simpa [matrixTotalTest, matrixCopySup, matrixPairSup, Finset.sum_sub_distrib] using H

/-- Concrete symmetrization, under only coordinate measurability,
independence and entry moment integrability. -/
theorem matrix_symmetrization_norm {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {p q h : ℝ} (hp : 0 < p) (hq : 1 ≤ q) (hh : 1 ≤ h)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) :
    lpNorm (matrixCenteredSup p q μ X) (ENNReal.ofReal h) μ ≤
      2 * lpNorm (fun ω => matrixRadMoment p q h (fun i j => X i j ω)) (ENNReal.ofReal h) μ := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  have hq0 : 0 < q := by linarith
  have hh0 : 0 < h := by linarith
  let F : (Fin m → Bool) → Ω → ℝ := fun σ ω => matrixSignedSup p q (fun i j => X i j ω) σ
  let C := matrixCenteredSup p q μ X
  let H := matrixCopySup p q X
  let P := matrixSignedCopySup p q X
  let R : Ω → ℝ := fun ω => matrixRadMoment p q h (fun i j => X i j ω)
  have hC0 (ω : Ω) : 0 ≤ C ω := matrixCenteredSup_nonneg hp hq0 μ X ω
  have hH0 (w : Ω × Ω) : 0 ≤ H w := matrixPairSup_nonneg hp hq0 _ _
  have hF0 (σ : Fin m → Bool) (ω : Ω) : 0 ≤ F σ ω := matrixSignedSup_nonneg hp hq0 _ σ
  have hP0 (σ : Fin m → Bool) (w : Ω × Ω) : 0 ≤ P σ w := matrixPairSup_nonneg hp hq0 _ _
  have J := symmetrization_jensen_power μ
    (fun (x : MatrixTestBall n p) ω => matrixTotalTest q (fun i j => X i j ω) x.val)
    (matrixTotalTest_integrable hp hq hh μ X hX hi) h hh C H
    (fun _ => rfl) hC0 hH0 (matrixTotalTest_diff_le_copySup hp hq0.le X)
    (matrixCenteredSup_moment_integrable hp hq hh μ X hX hi)
    (matrixCopySup_integrable hp hq hh μ X hX hi)
    (matrixCopySup_moment_integrable hp hq hh μ X hX hi)
  have S := symmetrization_signed_power μ (matrixSignComplement m) F H P h hh hF0 hP0
    (matrixSignedSup_moment_integrable hp hq hh μ X hX hi)
    (matrixSignedCopySup_moment_integrable hp hq hh μ X hX hi)
    (fun σ => matrixSignedCopySup_law hp hq0.le μ X hX hind σ h)
    (fun σ w => matrixSignedPairSup_le hp hq0 (fun i j => X i j w.1) (fun i j => X i j w.2) σ)
  have hRpow (ω : Ω) : (R ω)^h = (∑ σ, (F σ ω)^h)/(Fintype.card (Fin m → Bool) : ℝ) := by
    simpa [R,F,Fintype.card_fun] using matrixRadMoment_pow hp hq0 hh0 (fun i j => X i j ω)
  exact symmetrization_norm_from_power μ F C R h hh0
    (matrixCenteredSup_measurable hp hq hh μ X hX hi).aestronglyMeasurable
    ((matrixRadMoment_continuous hp hq0.le hh0).measurable.comp
      (measurable_random_matrix X hX)).aestronglyMeasurable
    hC0 (fun ω => matrixRadMoment_nonnegative hp hq0 _) 
    (matrixSignedSup_moment_integrable hp hq hh μ X hX hi) hRpow (J.trans S)

#print axioms matrixCenteredSup_bdd
#print axioms matrixCenteredSup_nonneg
#print axioms matrixCenteredSup_le
#print axioms matrixCenteredSup_moment_integrable
#print axioms matrixTotalTest_diff_le_copySup
#print axioms matrix_symmetrization_norm
end APSS

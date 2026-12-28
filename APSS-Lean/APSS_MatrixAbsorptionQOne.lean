module
public import APSS_MatrixAbsorptionConcrete
public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

/-- The q = 1 dual square function (the all-ones vector maximizes over the cube). -/
@[expose] noncomputable def matrixDualOne {m n : ℕ} (s : ℝ)
    (V : Fin m → Fin n → ℝ) : ℝ :=
  matrixDualTest s V (fun _ => 1)

theorem matrixDualTest_le_dualOne {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (V : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    matrixDualTest s V b ≤ matrixDualOne s V := by
  unfold matrixDualOne matrixDualTest
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply sq_le_sq.mpr
  rw [one_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb i)

theorem matrixDualOne_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {s : ℝ}
    (hs : 0 < s) (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => matrixDualOne s (fun i j => X i j ω)) := by
  have H : Continuous (fun V : Fin m → Fin n → ℝ => (V, (fun _ : Fin m => (1:ℝ)))) :=
    continuous_id.prodMk continuous_const
  have H' := (matrixDualTest_continuous (m := m) (n := n) hs).comp H
  have HC : Continuous (matrixDualOne (m := m) (n := n) s) := by
    change Continuous (fun V : Fin m → Fin n → ℝ => matrixDualTest s V (fun _ => 1))
    simpa only [Function.comp_def] using H'
  exact HC.measurable.comp (measurable_random_matrix X hX)

theorem matrixDualOne_moment_integrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {s r : ℝ} (hs : 1 ≤ s) (hr : 0 < r)
    (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ)
    (hX : ∀ i j, Measurable (X i j)) (hi : ∀ i j, Integrable (fun ω => |X i j ω|^r) μ) :
    Integrable (fun ω => (matrixDualOne s (fun i j => X i j ω))^r) μ := by
  have hs0 : 0 < s := by linarith
  have hm := matrixDualOne_measurable hs0 X hX
  have hD (ω : Ω) : 0 ≤ matrixDualOne s (fun i j => X i j ω) := matrixDualTest_nonneg s _ _
  have HL := (matrix_entrySum_memLp μ X r hr hX hi).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hD ω), Finset.sum_comm]
      exact matrixDualTest_le_entrySum hs _ _ (fun i => by norm_num))
  have H := HL.integrable_norm_rpow (by simp [hr]) ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hr.le, Real.norm_of_nonneg (hD _)] using H

theorem matrixRadMoment_qone {m n : ℕ} {p s h : ℝ}
    (hps : p.HolderConjugate s) (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k)
    (V : Fin m → Fin n → ℝ) :
    matrixRadMoment p 1 h V ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h) * matrixDualOne s V := by
  have H := matrix_rademacher_qone V p s h hps hsh k hk
  dsimp only at H
  unfold matrixRadMoment
  rw [show matrixSignedSup p 1 V = fun σ =>
    ⨆ y : ((fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
        {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}), ∑ i, radSign (σ i)*|y.val i|^ (1:ℝ)
    from funext (matrixSignedSup_image p 1 V)]
  simpa [matrixDualOne,matrixDualTest] using H

theorem matrix_absorption_qone {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {p s h : ℝ}
    (hps : p.HolderConjugate s) (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^h) μ)
    (hX2 : ∀ i j, MemLp (X i j) 2 μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) :
    lpNorm (fun ω => matrixOperator p 1 (fun i j => X i j ω)) (ENNReal.ofReal h) μ ≤
      matrixDOne p 1 A +
        2*(2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h) *
          lpNorm (fun ω => matrixDualOne s (fun i j => X i j ω)) (ENNReal.ofReal h) μ := by
  have hp := hps.left_pos
  have hs := hps.right_pos
  have hs1 : 1 ≤ s := hps.symm.lt.le
  have hh : 1 ≤ h := hs1.trans hsh
  have hh0 : 0 < h := by linarith
  let C : ℝ := (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let D : Ω → ℝ := fun ω => matrixDualOne s (fun i j => X i j ω)
  let R : Ω → ℝ := fun ω => matrixRadMoment p 1 h (fun i j => X i j ω)
  have hd : MemLp D (ENNReal.ofReal h) μ :=
    memLp_of_nonneg_power_integrable μ D h hh0 (matrixDualOne_measurable hs X hX)
      (fun _ => matrixDualTest_nonneg s _ _) (matrixDualOne_moment_integrable hs1 hh0 μ X hX hi)
  have HM := matrix_center_norm hp (q := 1) le_rfl (by norm_num) hh μ X A hX hind
    (by simpa only [mul_one] using hi) hX2 hcenter hvar
  have HM' : lpNorm (fun ω => matrixOperator p 1 (fun i j => X i j ω)) (ENNReal.ofReal h) μ ≤
      matrixDOne p 1 A + 2*lpNorm R (ENNReal.ofReal h) μ := by
    simpa only [mul_one,Real.rpow_one,R] using HM
  have H := lpNorm_mono_real (hd.const_smul C) (f := R)
    (fun ω => by
      rw [Real.norm_of_nonneg (matrixRadMoment_nonnegative hp (by norm_num) _)]
      exact matrixRadMoment_qone hps hsh k hk _)
  rw [lpNorm_const_smul] at H
  change lpNorm R (ENNReal.ofReal h) μ ≤ ‖C‖ * lpNorm D (ENNReal.ofReal h) μ at H
  rw [Real.norm_of_nonneg hC] at H
  change _ ≤ _ + 2*C*lpNorm D (ENNReal.ofReal h) μ
  linarith

#print axioms matrixDualOne
#print axioms matrixDualTest_le_dualOne
#print axioms matrixDualOne_measurable
#print axioms matrixDualOne_moment_integrable
#print axioms matrixRadMoment_qone
#print axioms matrix_absorption_qone
end APSS

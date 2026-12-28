module
public import APSS_MatrixAbsorptionInfinity
public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
set_option maxHeartbeats 1000000

/-- Exact moment exponent of the finite-p absorption lemma. -/
@[expose] noncomputable def absorptionExponent (p q : ℝ) : ℝ :=
  max 2 (1/q-1/p)⁻¹

theorem absorptionExponent_lower {p q : ℝ} (hq : 1 ≤ q) (hqp : q < p) :
    p/(p-1) ≤ absorptionExponent p q / q := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hpq : 0 < p-q := by linarith
  have he : (1/q-1/p)⁻¹ = p*q/(p-q) := by
    field_simp
  unfold absorptionExponent
  rw [he]
  calc
    p/(p-1) ≤ p/(p-q) := div_le_div_of_nonneg_left hp0.le hpq (by linarith)
    _ = (p*q/(p-q))/q := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hq0.le

theorem memLp_from_abs_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) {r : ℝ} (hr : 0 < r) (hf : Measurable f)
    (hi : Integrable (fun ω => |f ω|^r) μ) : MemLp f (ENNReal.ofReal r) μ := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [hr]) ENNReal.ofReal_ne_top).1
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using hi

theorem memLp_two_from_abs_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) {r : ℝ} (hr : 2 ≤ r) (hf : Measurable f)
    (hi : Integrable (fun ω => |f ω|^r) μ) : MemLp f 2 μ := by
  apply (memLp_from_abs_moment μ f (by linarith) hf hi).mono_exponent
  exact_mod_cast ENNReal.ofReal_le_ofReal hr

theorem matrix_absorption_manuscript_finite {p q : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ),
    (∀ i j, Measurable (X i j)) →
    iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |X i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, X i j ω ∂μ) = 0) →
    (∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) →
    lpNorm (fun ω => matrixOperator p q (fun i j => X i j ω))
        (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      2^(1/q)*matrixDOne p q A +
        C*lpNorm (fun ω => matrixDualSup (p/(p-1)) (q/(q-1)) (fun i j => X i j ω))
          (ENNReal.ofReal (absorptionExponent p q)) μ := by
  let r := absorptionExponent p q
  let h := r/q
  have hp1 : 1 < p := hq.trans hqp
  have hq0 : 0 < q := by linarith
  have hps : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hqt : q.HolderConjugate (q/(q-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  have hsh : p/(p-1) ≤ h := absorptionExponent_lower hq.le hqp
  obtain ⟨k,hk⟩ := exists_nat_ge h
  have hr : 2 ≤ r := le_max_left _ _
  have he : h*q = r := div_mul_cancel₀ r hq0.ne'
  obtain ⟨C,hC,H⟩ := matrix_absorption_concrete hq hqp hq2 hps hqt hsh k hk
  refine ⟨4*C, by positivity, ?_⟩
  intro m n Ω _ μ _ X A hX hind hi hc hv
  have hi' : ∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ := by
    rw [he]; exact hi
  have H' := H m n Ω μ X A hX hind hi'
    (fun i j => memLp_two_from_abs_moment μ (X i j) hr (hX i j) (hi i j)) hc hv
  rw [he] at H'
  exact H'

theorem matrix_absorption_manuscript_qone {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ),
    (∀ i j, Measurable (X i j)) →
    iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |X i j ω|^(absorptionExponent p 1)) μ) →
    (∀ i j, (∫ ω, X i j ω ∂μ) = 0) →
    (∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) →
    lpNorm (fun ω => matrixOperator p 1 (fun i j => X i j ω))
        (ENNReal.ofReal (absorptionExponent p 1)) μ ≤
      2*matrixDOne p 1 A +
        C*lpNorm (fun ω => matrixDualOne (p/(p-1)) (fun i j => X i j ω))
          (ENNReal.ofReal (absorptionExponent p 1)) μ := by
  let r := absorptionExponent p 1
  have hps : p.HolderConjugate (p/(p-1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hsh : p/(p-1) ≤ r := by
    simpa only [div_one] using absorptionExponent_lower (q := 1) le_rfl hp
  have hr : 2 ≤ r := le_max_left _ _
  obtain ⟨k,hk⟩ := exists_nat_ge r
  let C : ℝ := 2*(2*(k.factorial : ℝ)*Real.exp (1/2))^(1/r)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro m n Ω _ μ _ X A hX hind hi hc hv
  have H := matrix_absorption_qone hps hsh k hk μ X A hX hind hi
    (fun i j => memLp_two_from_abs_moment μ (X i j) hr (hX i j) (hi i j)) hc hv
  have hd := matrixDOne_nonneg (p := p) (q := 1) (by linarith) (by norm_num) A
  change _ ≤ matrixDOne p 1 A + C * _ at H
  linarith

theorem matrix_absorption_manuscript_infinity {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^(2:ℝ)) μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) :
    lpNorm (fun ω => matrixCubeOperator (fun i j => X i j ω)) 2 μ ≤
      2*matrixDualOne 1 (fun j i => A i j) +
        2*(2*((2:ℕ).factorial : ℝ)*Real.exp (1/2))^(1/(2:ℝ)) *
          lpNorm (fun ω => matrixDualOne 1 (fun i j => X i j ω)) 2 μ := by
  have H := matrix_absorption_infinity_qone (h := 2) le_rfl 2 (by norm_num)
    μ X A hX hind hi
    (fun i j => memLp_two_from_abs_moment μ (X i j) le_rfl (hX i j) (hi i j)) hcenter hvar
  have hd : 0 ≤ matrixDualOne 1 (fun j i => A i j) := matrixDualTest_nonneg 1 _ _
  norm_num only [ENNReal.ofReal_ofNat] at H
  linarith

#print axioms absorptionExponent
#print axioms absorptionExponent_lower
#print axioms memLp_from_abs_moment
#print axioms memLp_two_from_abs_moment
#print axioms matrix_absorption_manuscript_finite
#print axioms matrix_absorption_manuscript_qone
#print axioms matrix_absorption_manuscript_infinity
end APSS

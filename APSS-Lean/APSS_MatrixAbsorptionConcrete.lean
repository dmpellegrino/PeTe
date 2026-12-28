module
public import APSS_MatrixHomogeneity
public section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS

theorem matrixSignedSup_image {m n : ℕ} (p q : ℝ) (V : Fin m → Fin n → ℝ)
    (σ : Fin m → Bool) :
    matrixSignedSup p q V σ =
      ⨆ y : ((fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
          {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}), ∑ i, radSign (σ i)*|y.val i|^q := by
  unfold matrixSignedSup
  change sSup _ = sSup _
  congr 1
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨⟨fun i => ∑ j, V i j*x.val j, ⟨x.val,x.property,rfl⟩⟩,?_⟩
    rfl
  · rintro ⟨y,rfl⟩
    obtain ⟨x,hx,he⟩ := y.property
    refine ⟨⟨x,hx⟩,?_⟩
    simp only [matrixRowPower]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (∑ j, V i j*x j) = y.val i from congrFun he i]

theorem matrixRadMoment_le_operator {m n : ℕ} {p q h : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hh : 0 < h) (V : Fin m → Fin n → ℝ) :
    matrixRadMoment p q h V ≤ (matrixOperator p q V)^q := by
  unfold matrixRadMoment
  rw [← radLp_const m _ h (Real.rpow_nonneg (matrixOperator_nonneg hp hq V) _) hh]
  exact radLp_mono hh (matrixSignedSup_nonneg hp hq V)
    (fun σ => (matrixSignedSup_le_powerSup hp hq V σ).trans_eq (matrixOperator_pow hp hq V).symm)

/-- Concrete pointwise clipping bound, including the zero-operator case. -/
theorem matrixRadMoment_clipping {p q s t h : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2)
    (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t)
    (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (V : Fin m → Fin n → ℝ),
      matrixRadMoment p q h V ≤ (1/4)*(matrixOperator p q V)^q +
        C*(matrixOperator p q V)^(q-1)*matrixDualSup s t V := by
  obtain ⟨C,hC,H⟩ := matrix_clipping_scaled hq hqp hq2 hps hqt hsh k hk
  have hp := hps.left_pos
  have hs := hps.right_pos
  have ht := hqt.right_pos
  have hh : 0 < h := hs.trans_le hsh
  have hq0 : 0 < q := by linarith
  refine ⟨C,hC,?_⟩
  intro m n V
  rcases eq_or_lt_of_le (matrixOperator_nonneg hp hq0 V) with hz | hz
  · have H' := matrixRadMoment_le_operator hp hq0 hh V
    rw [← hz] at H' ⊢
    simpa [Real.zero_rpow hq0.ne', Real.zero_rpow (show q-1 ≠ 0 by linarith)] using H'
  have H' := H m n V (matrixOperator p q V) (matrixDualSup s t V)
    hz (matrixDualSup_nonneg hs ht V) (matrixOperator_global hp hq0 V)
    (matrixDualSup_global hs ht V)
  dsimp only at H'
  unfold matrixRadMoment
  rw [show matrixSignedSup p q V = fun σ =>
    ⨆ y : ((fun x : Fin n → ℝ => fun i => ∑ j, V i j*x j) ''
        {x : Fin n → ℝ | ∑ j, |x j|^p ≤ 1}), ∑ i, radSign (σ i)*|y.val i|^q
    from funext (matrixSignedSup_image p q V)]
  exact H'

/-- Finite-exponent absorption with both square functions concrete.
The constant is fixed before the dimensions, matrix and probability space. -/
theorem matrix_absorption_concrete {p q s t h : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2)
    (hps : p.HolderConjugate s) (hqt : q.HolderConjugate t)
    (hsh : s ≤ h) (k : ℕ) (hk : h ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ),
    (∀ i j, Measurable (X i j)) →
    iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |X i j ω|^(h*q)) μ) →
    (∀ i j, MemLp (X i j) 2 μ) →
    (∀ i j, (∫ ω, X i j ω ∂μ) = 0) →
    (∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) →
    lpNorm (fun ω => matrixOperator p q (fun i j => X i j ω)) (ENNReal.ofReal (h*q)) μ ≤
      2^(1/q)*matrixDOne p q A +
        4*C*lpNorm (fun ω => matrixDualSup s t (fun i j => X i j ω)) (ENNReal.ofReal (h*q)) μ := by
  obtain ⟨C,hC,H⟩ := matrixRadMoment_clipping hq hqp hq2 hps hqt hsh k hk
  have hp := hps.left_pos
  have hs := hps.right_pos
  have ht := hqt.right_pos
  have hs1 : 1 ≤ s := hps.symm.lt.le
  have hh : 1 ≤ h := hs1.trans hsh
  have hq0 : 0 < q := by linarith
  have hr : 0 < h*q := by positivity
  refine ⟨C,hC,?_⟩
  intro m n Ω _ μ _ X A hX hind hi hX2 hc hv
  exact absorption_from_symmetrized μ
    (fun ω => matrixOperator p q (fun i j => X i j ω))
    (fun ω => matrixDualSup s t (fun i j => X i j ω))
    (fun ω => matrixRadMoment p q h (fun i j => X i j ω))
    h q (matrixDOne p q A) C hh hq (matrixDOne_nonneg hp hq0 A) hC
    (matrixOperator_measurable hp hq0 X hX) (matrixDualSup_measurable hs ht X hX)
    (fun _ => matrixOperator_nonneg hp hq0 _) (fun _ => matrixDualSup_nonneg hs ht _)
    (fun _ => matrixRadMoment_nonnegative hp hq0 _)
    (matrixOperator_moment_integrable hp hq.le hr μ X hX hi)
    (matrixDualSup_moment_integrable hs1 ht hr μ X hX hi)
    (fun ω => H m n (fun i j => X i j ω))
    (matrix_center_norm hp hq.le hq2.le hh μ X A hX hind hi hX2 hc hv)

#print axioms matrixSignedSup_image
#print axioms matrixRadMoment_le_operator
#print axioms matrixRadMoment_clipping
#print axioms matrix_absorption_concrete
end APSS

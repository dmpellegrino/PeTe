import APSS_TheoremASharpnessAssembly
import APSS_MatrixAbsorptionQOne
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section
def SharpUniformQOne (p u C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → Ω → ℝ),
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^u) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^u ∂μ) = 1) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    (∫ ω, matrixOperator p 1 (fun i j => A i j * Z i j ω) ∂μ) ≤
      C*(matrixDOne p 1 A + matrixDualOne (p/(p-1)) A)

theorem sharp_sparse_qone_estimate {p u C : ℝ} (hu : 0 < u)
    (H : SharpUniformQOne p u C) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    (∫ ω, matrixOperator p 1 (fun i j => A i j * sharpSparseValue (sharpAmplitude n u) (ω (i,j)))
      ∂(sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn))) ≤
      C*(matrixDOne p 1 A + matrixDualOne (p/(p-1)) A) := by
  apply H
  · exact fun _ _ => Measurable.of_discrete
  · exact sharpSparseProduct_indep _ _ _
  · exact fun _ _ => sharp_integrable_finite _ _
  · intro i j
    rw [sharpSparseProduct_integral_eval _ _ _ (i,j) (fun x => |sharpSparseValue (sharpAmplitude n u) x|^u)]
    exact sharp_sparse_normalized_integral hn hu
  · intro i j
    rw [sharpSparseProduct_integral_eval _ _ _ (i,j) (sharpSparseValue (sharpAmplitude n u))]
    exact sharpSparse_integral _ _

theorem sharp_diagonal_one {n : ℕ} {s : ℝ} :
    matrixDualOne s (sharpDiagonal n) = (n:ℝ)^(1/s) := by
  unfold matrixDualOne matrixDualTest
  have H (j : Fin n) : (∑ i, ((1:ℝ) * sharpDiagonal n i j)^2) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [sharpDiagonal]
    · intro i _ hij; simp [sharpDiagonal,hij]
    · simp
  simp_rw [H,Real.one_rpow]
  simp

theorem sharp_dense_one {n : ℕ} {s : ℝ} (hs : 0 < s) :
    matrixDualOne s (sharpDense n) = (n:ℝ)^(1/s+1/2) := by
  unfold matrixDualOne matrixDualTest
  simp only [sharpDense,mul_one,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _),show s/2*(1/s)=1/2 by field_simp,
      ← Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by positivity) (by norm_num)]

theorem theoremA_sharp_qone {p u C : ℝ} (hp : 1 < p)
    (hu : 0 < u) (hC : 0 ≤ C) (H : SharpUniformQOne p u C) :
    max 2 (1-1/p)⁻¹ ≤ u := by
  let q : ℝ := 1
  have hqp : q < p := hp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by norm_num [q]
  let δ := 1/q-1/p
  have hδ : 0 < δ := sub_pos.mpr
    ((div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hp0 hq0).mpr hqp)
  let s := p/(p-1)
  have hs : 0 < s := div_pos hp0 (by linarith)
  have hδ' : 1/s = δ := by
    dsimp [s,δ,q]
    field_simp <;> ring
  have hd (n : ℕ) : matrixDOne p q (sharpDiagonal n) ≤ (n:ℝ)^δ := by
    unfold matrixDOne
    rw [show (fun j i => sharpDiagonal n i j) = sharpDiagonal n by
      funext i j; simp [sharpDiagonal,eq_comm]]
    exact sharpDiagonal_dual hq0 hqp
  have hd' (n : ℕ) : matrixDualOne s (sharpDiagonal n) ≤ (n:ℝ)^δ := by
    rw [← hδ',sharp_diagonal_one]
  have Hau : 1/u ≤ δ := by
    apply sharp_power_bound_exponent (show 0 ≤ 8*C by positivity)
    intro n hn
    have hn' : 0 < n := by omega
    have Hlo := sharp_sparse_diagonal_lower (n := n) hp0 hq0
      (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
    have Hup := sharp_sparse_qone_estimate hu H hn' (sharpDiagonal n)
    rw [abs_of_nonneg (sharpAmplitude_nonneg n u)] at Hlo
    have Hbound := Hlo.trans (Hup.trans (mul_le_mul_of_nonneg_left (add_le_add (hd n) (hd' n)) hC))
    have Hprob := sharp_exactly_one_bound hn'
    change (1:ℝ)/4 ≤ (n:ℝ)*(sharpρ n)*(1-sharpρ n)^(n-1) at Hprob
    have Hsmall := mul_le_mul_of_nonneg_right Hprob (sharpAmplitude_nonneg n u)
    have Hsmall' := mul_le_mul_of_nonneg_left (sharpAmplitude_ge (n := n) hu) (by norm_num : (0:ℝ)≤1/4)
    linarith [Hsmall'.trans (Hsmall.trans Hbound)]
  have hdu : δ⁻¹ ≤ u := by
    rw [← one_div]
    exact (div_le_iff₀ hδ).mpr (by linarith [(div_le_iff₀ hu).mp Hau])
  apply max_le
  · by_cases h : δ⁻¹ < 2
    · have hδ₂ : (1:ℝ)/2 < δ := by
        have HH := (div_lt_iff₀ hδ).mp (show 1/δ < 2 by simpa [one_div] using h)
        linarith
      have hp2 : 2 < p := by
        by_contra! hp2
        have Hp := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2) hp0).mpr hp2
        dsimp [δ,q] at hδ₂
        linarith
      have hDense (n : ℕ) : matrixDOne p q (sharpDense n) ≤ (n:ℝ)^(δ+1/2) := by
        unfold matrixDOne
        change matrixDualSup q p (sharpDense n) ≤ _
        convert sharpDense_dual (n := n) hq0 hp2 using 1
        congr 1
        dsimp [δ]
        ring
      have hDense' (n : ℕ) : matrixDualOne s (sharpDense n) ≤ (n:ℝ)^(δ+1/2) := by
        rw [← hδ',sharp_dense_one hs]
      have Hpow : 1-1/p+1/u ≤ 1-1/p+1/2 := by
        apply sharp_power_bound_exponent (show 0 ≤ 8*C by positivity)
        intro n hn
        have hn' : 0 < n := by omega
        have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
        have Hlo := sharp_sparse_dense_lower hp0 (by norm_num [q] : 1≤q)
          hn' (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
        have Hup := sharp_sparse_qone_estimate hu H hn' (sharpDense n)
        simp only [sharpDense,one_mul] at Hup
        rw [abs_of_nonneg (sharpAmplitude_nonneg n u)] at Hlo
        have Hup' := Hup.trans (mul_le_mul_of_nonneg_left (add_le_add (hDense n) (hDense' n)) hC)
        have Hb := Hlo.trans (mul_le_mul_of_nonneg_left Hup' (Real.rpow_nonneg hn0.le _))
        have Hprob := sharp_exactly_one_bound hn'
        change (1:ℝ)/4 ≤ (n:ℝ)*(sharpρ n)*(1-sharpρ n)^(n-1) at Hprob
        have hsmall := mul_le_mul_of_nonneg_left Hprob hn0.le
        have hsmall' := mul_le_mul_of_nonneg_right hsmall
          (mul_nonneg (sharpAmplitude_nonneg n u) (Real.rpow_nonneg hn0.le (-1/p)))
        have hsmall'' := mul_le_mul_of_nonneg_right (sharpAmplitude_ge (n := n) hu) (Real.rpow_nonneg hn0.le (-1/p))
        have hsmall''' := mul_le_mul_of_nonneg_left hsmall'' (by positivity : 0 ≤ (n:ℝ)*(1/4))
        have Hall := hsmall'''.trans (hsmall'.trans Hb)
        have hL : (n:ℝ)*(1/4)*((n:ℝ)^(1/u)*(n:ℝ)^(-1/p)) =
            (1/4)*(n:ℝ)^(1-1/p+1/u) := by
          rw [← Real.rpow_add hn0,show (n:ℝ)*(1/4)*(n:ℝ)^(1/u + -1/p) =
            (1/4)*((n:ℝ)*(n:ℝ)^(1/u + -1/p)) by ring]
          have H := Real.rpow_add hn0 1 (1/u + -1/p)
          rw [Real.rpow_one] at H
          rw [← H]
          congr 2
          ring
        have hR : (n:ℝ)^(1-1/q)*(C*((n:ℝ)^(δ+1/2)+(n:ℝ)^(δ+1/2))) =
            2*C*(n:ℝ)^(1-1/p+1/2) := by
          rw [show (n:ℝ)^(1-1/q)*(C*((n:ℝ)^(δ+1/2)+(n:ℝ)^(δ+1/2))) =
             2*C*((n:ℝ)^(1-1/q)*(n:ℝ)^(δ+1/2)) by ring,← Real.rpow_add hn0]
          congr 2
          dsimp [δ]
          ring
        rw [hL,hR] at Hall
        linarith
      have Huu : 1/u ≤ (1:ℝ)/2 := by linarith
      linarith [(div_le_iff₀ hu).mp Huu]
    · exact (le_of_not_gt h).trans hdu
  · simpa [δ,q] using hdu

#print axioms theoremA_sharp_qone
end
end APSS

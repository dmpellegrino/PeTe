import APSS_TheoremASharpnessExpectation
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

def sharpρ (n : ℕ) : ℝ := 1/(2*(n:ℝ))
def sharpAmplitude (n : ℕ) (u : ℝ) : ℝ := (2*(n:ℝ))^(1/u)

theorem sharpρ_nonneg (n : ℕ) : 0 ≤ sharpρ n := by unfold sharpρ; positivity
theorem sharpρ_le_one {n : ℕ} (hn : 0 < n) : sharpρ n ≤ 1 := by
  have H : (1:ℝ) ≤ n := by exact_mod_cast hn
  unfold sharpρ
  exact (div_le_iff₀ (by linarith : 0 < (2:ℝ)*n)).mpr (by linarith)
theorem sharpAmplitude_nonneg (n : ℕ) (u : ℝ) : 0 ≤ sharpAmplitude n u := by
  unfold sharpAmplitude; positivity
theorem sharpAmplitude_ge {n : ℕ} {u : ℝ} (hu : 0 < u) :
    (n:ℝ)^(1/u) ≤ sharpAmplitude n u := by
  unfold sharpAmplitude
  exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

theorem sharp_sparse_normalized_integral {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 < u) :
    ∫ x, |sharpSparseValue (sharpAmplitude n u) x|^u ∂
       (sharpSparsePMF (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn)).toMeasure = 1 := by
  rw [sharpSparse_moment _ _ hu, abs_of_nonneg (sharpAmplitude_nonneg n u)]
  unfold sharpAmplitude sharpρ
  rw [← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)*n), one_div_mul_cancel hu.ne',Real.rpow_one]
  field_simp

/-- A uniform first-mean estimate for all finite matrices and independent centered
multipliers of unit u-power integral. -/
def SharpUniformEstimate (p q u C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → Ω → ℝ),
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^u) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^u ∂μ) = 1) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    (∫ ω, matrixOperator p q (fun i j => A i j * Z i j ω) ∂μ) ≤
      C*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A)

theorem sharp_sparse_estimate {p q u C : ℝ} (hu : 0 < u)
    (H : SharpUniformEstimate p q u C) {n : ℕ} (hn : 0 < n)
    (A : Fin n → Fin n → ℝ) :
    (∫ ω, matrixOperator p q (fun i j => A i j * sharpSparseValue (sharpAmplitude n u) (ω (i,j)))
      ∂(sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn))) ≤
      C*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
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

theorem theoremA_sharp_finite {p q u C : ℝ} (hq : 1 < q) (hqp : q < p)
    (hu : 0 < u) (hC : 0 ≤ C) (H : SharpUniformEstimate p q u C) :
    max 2 (1/q-1/p)⁻¹ ≤ u := by
  have hp : 1 < p := hq.trans hqp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let δ := 1/q-1/p
  have hδ : 0 < δ := sub_pos.mpr
    ((div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hp0 hq0).mpr hqp)
  let s := p/(p-1)
  let t := q/(q-1)
  have hs : 0 < s := div_pos hp0 (by linarith)
  have hst : s < t := by
    dsimp [s,t]
    apply (div_lt_div_iff₀ (by linarith : 0<p-1) (by linarith : 0<q-1)).mpr
    nlinarith
  have hδ' : 1/s-1/t = δ := by
    dsimp [s,t,δ]
    field_simp <;> ring
  have hd (n : ℕ) : matrixDOne p q (sharpDiagonal n) ≤ (n:ℝ)^δ := by
    unfold matrixDOne
    rw [show (fun j i => sharpDiagonal n i j) = sharpDiagonal n by
      funext i j; simp [sharpDiagonal,eq_comm]]
    exact sharpDiagonal_dual hq0 hqp
  have hd' (n : ℕ) : matrixDualSup s t (sharpDiagonal n) ≤ (n:ℝ)^δ := by
    rw [← hδ']
    exact sharpDiagonal_dual hs hst
  have Hau : 1/u ≤ δ := by
    apply sharp_power_bound_exponent (show 0 ≤ 8*C by positivity)
    intro n hn
    have hn' : 0 < n := by omega
    have Hlo := sharp_sparse_diagonal_lower (n := n) hp0 hq0
      (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
    have Hup := sharp_sparse_estimate hu H hn' (sharpDiagonal n)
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
        have Hq := (div_lt_one hq0).mpr hq
        have Hp := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2) hp0).mpr hp2
        dsimp [δ] at hδ₂
        linarith
      have hq2 : q < 2 := by
        by_contra! hq2
        have Hq := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hq0 (by norm_num : (0:ℝ)<2)).mpr hq2
        have Hp : 0 < 1/p := by positivity
        dsimp [δ] at hδ₂
        linarith
      have ht2 : 2 < t := by
        dsimp [t]
        exact (lt_div_iff₀ (by linarith : 0<q-1)).mpr (by linarith)
      have hDense (n : ℕ) : matrixDOne p q (sharpDense n) ≤ (n:ℝ)^(δ+1/2) := by
        unfold matrixDOne
        change matrixDualSup q p (sharpDense n) ≤ _
        convert sharpDense_dual (n := n) hq0 hp2 using 1
        congr 1
        dsimp [δ]
        ring
      have hDense' (n : ℕ) : matrixDualSup s t (sharpDense n) ≤ (n:ℝ)^(δ+1/2) := by
        convert sharpDense_dual (n := n) hs ht2 using 1
        congr 1
        linarith
      have Hpow : 1-1/p+1/u ≤ 1-1/p+1/2 := by
        apply sharp_power_bound_exponent (show 0 ≤ 8*C by positivity)
        intro n hn
        have hn' : 0 < n := by omega
        have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
        have Hlo := sharp_sparse_dense_lower hp0 (by linarith : 1≤q)
          hn' (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
        have Hup := sharp_sparse_estimate hu H hn' (sharpDense n)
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
  · exact hdu

#print axioms theoremA_sharp_finite
#print axioms sharp_sparse_normalized_integral
#print axioms sharp_sparse_estimate
end
end APSS

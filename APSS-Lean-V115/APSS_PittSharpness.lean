import APSS_PittSharpnessProbability
import APSS_PittSharpnessTests

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

/-- Optimal integrability exponent in the first expectation bound of Theorem D.
Even finite-rank deterministic operators and uniformly bounded multipliers
with centered independent unit u-integrals force the claimed exponent. -/
theorem theoremD_sharp {p q u C : ℝ} (hq : 1 ≤ q) (hqp : q < p)
    (hu : 0 < u) (hC : 0 ≤ C)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (H : PittSharpUniform p q u C) :
    max 2 (1/q-1/p)⁻¹ ≤ u := by
  have hp : 1 ≤ p := hq.trans hqp.le
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let δ := 1/q-1/p
  have hδ : 0 < δ := sub_pos.mpr
    ((div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hp0 hq0).mpr hqp)
  have Hau : 1/u ≤ δ := by
    apply sharp_power_bound_exponent (show 0 ≤ 4*C by positivity)
    intro n hn
    have hn' : 0 < n := by omega
    have Hlo := sharp_sparse_diagonal_lower (n := n) hp0 hq0
      (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
    have Hup := pittSharpFiniteSparse_estimate hp hq hu hC H hn' (sharpDiagonal n)
    rw [abs_of_nonneg (sharpAmplitude_nonneg n u)] at Hlo
    have Hbound := Hlo.trans (Hup.trans (mul_le_mul_of_nonneg_left (pittDiagonal_operator_le (n := n) hq0 hqp) hC))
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
        have Hq := (div_le_one hq0).mpr hq
        have Hp := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<2) hp0).mpr hp2
        dsimp [δ] at hδ₂
        linarith
      have hq2 : q < 2 := by
        by_contra! hq2
        have Hq := (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hq0 (by norm_num : (0:ℝ)<2)).mpr hq2
        have Hp : 0 < 1/p := by positivity
        dsimp [δ] at hδ₂
        linarith
      obtain ⟨D,hD,HD⟩ := pittSignMatrix_exists hq hp2 hq2
      have Hpow : 1-1/p+1/u ≤ 1-1/p+1/2 := by
        apply sharp_power_bound_exponent (show 0 ≤ 4*C*D by positivity)
        intro n hn
        have hn' : 0 < n := by omega
        have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
        obtain ⟨A,hA,hAnorm⟩ := HD n hn'
        have Hlo := pitt_sparse_signed_lower A hA hp0 hq
          hn' (sharpρ_nonneg n) (sharpρ_le_one hn') (a := sharpAmplitude n u)
        have Hup := pittSharpFiniteSparse_estimate hp hq hu hC H hn' A
        rw [abs_of_nonneg (sharpAmplitude_nonneg n u)] at Hlo
        have Hup' := Hup.trans (mul_le_mul_of_nonneg_left hAnorm hC)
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
          have E := Real.rpow_add hn0 1 (1/u + -1/p)
          rw [Real.rpow_one] at E
          rw [← E]
          congr 2
          ring
        have hR : (n:ℝ)^(1-1/q)*(C*(D*(n:ℝ)^(1/2+1/q-1/p))) =
            C*D*(n:ℝ)^(1-1/p+1/2) := by
          rw [show (n:ℝ)^(1-1/q)*(C*(D*(n:ℝ)^(1/2+1/q-1/p))) =
             C*D*((n:ℝ)^(1-1/q)*(n:ℝ)^(1/2+1/q-1/p)) by ring,← Real.rpow_add hn0]
          congr 2
          ring
        rw [hL,hR] at Hall
        linarith
      have Huu : 1/u ≤ (1:ℝ)/2 := by linarith
      linarith [(div_le_iff₀ hu).mp Huu]
    · exact (le_of_not_gt h).trans hdu
  · exact hdu

#print axioms theoremD_sharp
end
end APSS

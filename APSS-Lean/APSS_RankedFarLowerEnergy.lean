import APSS_RankedFarEnergy

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Lower-block energy is bounded by the manuscript's exponential envelope,
even after transposing the bilinear test. -/
theorem rankedFar_lower_energy {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) (col : Fin n → ℕ)
    {p q v t : ℝ} (hpt : p.HolderConjugate t) (hpq : p ≤ q) (hq2 : q < 2)
    (hqv : q.HolderConjugate v)
    (hcol : ∀ j, (∑ i, |A i j|^q) ≤ 1)
    (hc : ∀ j, (2:ℝ)^(col j) ≤ c j)
    (hw : ∀ i j, |A i j|^t ≤ 2*Real.exp (r i-c j))
    (k : ℕ) (x : Fin m → ℝ) (hx : ∑ i, |x i|^v ≤ 1) (y : rectangleDualBall n t) :
    (∑ j ∈ Finset.univ.filter (fun j => col j=k), ∑ i,
        (rankedBlock_lowerPart A r col t i j)^2*(x i)^2*(y.val j)^2) ≤
        (2/(Real.exp ((2:ℝ)^k/(16*t)))^2)^2 := by
  classical
  let B : Fin m → Fin n → ℝ := fun i j => if col j=k then rankedBlock_lowerPart A r col t i j else 0
  let L : ℝ := (2:ℝ)^k
  have hL : 0 < L := by dsimp [L]; positivity
  have hp := hpt.lt
  have hq := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have ht0 := hpt.symm.left_pos
  have ht2 : 2 ≤ t := by
    rw [(Real.holderConjugate_iff_eq_conjExponent hp).mp hpt]
    apply (le_div_iff₀ (by linarith : 0 < p-1)).mpr
    linarith
  have hqt : q/t ≤ 1 := (div_le_one ht0).mpr (by linarith)
  have hqt0 : 0 ≤ q/t := by positivity
  have hy : ∑ j, |y.val j|^p ≤ 1 := by
    rw [(Real.holderConjugate_iff_eq_conjExponent hpt.symm.lt).mp hpt.symm]
    simpa [show t ≠ 1 by linarith] using y.property
  have hmask : ∀ i j, |B i j|^q ≤ |A i j|^q := by
    intro i j
    by_cases h₁ : col j=k <;> by_cases h₂ : r i<(2:ℝ)^k/(16*t) <;>
      simp [B,rankedBlock_lowerPart,h₁,h₂,Real.zero_rpow hq0.ne',Real.rpow_nonneg (abs_nonneg _) _]
  have hcap (i : Fin m) (j : Fin n) : |B i j|^q ≤ (2/(Real.exp (L/(16*t)))^2)^2 := by
    by_cases h₁ : col j=k
    · by_cases h₂ : r i < L/(16*t)
      · have Hc := hc j
        rw [h₁] at Hc
        have HL : L/(16*t) ≤ L/2 := by
          apply (div_le_iff₀ (by positivity : 0 < 16*t)).mpr
          nlinarith
        have Hsmall : r i-c j ≤ -(L/2) := by dsimp [L] at *; linarith
        have Hexp := Real.exp_le_exp.mpr Hsmall
        have Hpower := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (A i j)) _)
          ((hw i j).trans (mul_le_mul_of_nonneg_left Hexp (by norm_num))) hqt0
        rw [← Real.rpow_mul (abs_nonneg _),show t*(q/t)=q by field_simp] at Hpower
        have Hq : -(L/2)*(q/t) ≤ -(4*(L/(16*t))) := by
          have Hq' : -(L*q/2) ≤ -(L/4) := by nlinarith
          have H' := div_le_div_of_nonneg_right Hq' ht0.le
          calc
            _ = -(L*q/2)/t := by ring
            _ ≤ _ := H'
            _ = _ := by field_simp; norm_num
        calc
          _ = |A i j|^q := by simp [B,rankedBlock_lowerPart,h₁,h₂,L]
          _ ≤ (2*Real.exp (-(L/2)))^(q/t) := Hpower
          _ = (2:ℝ)^(q/t)*Real.exp (-(L/2)*(q/t)) := by rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le,← Real.exp_mul]
          _ ≤ 4*Real.exp (-(4*(L/(16*t)))) :=
            mul_le_mul ((Real.rpow_le_self_of_one_le (by norm_num) hqt).trans (by norm_num))
              (Real.exp_le_exp.mpr Hq) (Real.exp_pos _).le (by norm_num)
          _ = _ := by rw [div_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_neg,div_eq_mul_inv]; norm_num; ring_nf
      · simp [B,rankedBlock_lowerPart,h₁,h₂,Real.zero_rpow hq0.ne',L,sq_nonneg] at *
    · simp [B,h₁,Real.zero_rpow hq0.ne',sq_nonneg]
  have H := rankedFar_energy_cap B hp hpq hq2 hqv (show 0 < (2/(Real.exp (L/(16*t)))^2)^2 by positivity)
    (fun j => (Finset.sum_le_sum (fun i _ => hmask i j)).trans (hcol j)) hcap y.val x hy hx
  rw [Finset.sum_comm] at H
  rw [Finset.sum_filter]
  convert H using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : col j=k
  · simp [B,hj,mul_comm,mul_assoc]
  · simp [B,hj]

#print axioms rankedFar_lower_energy
end
end APSS

import APSS_RankedFarBlocks

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The weak variance estimate for coefficients bounded in q-th power by K,
under column q-mass at most one. -/
theorem rankedFar_energy_cap {m n : ℕ} (B : Fin m → Fin n → ℝ)
    {p q v K : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hqv : q.HolderConjugate v) (hK : 0 < K)
    (hcol : ∀ j, (∑ i, |B i j|^q) ≤ 1)
    (hcap : ∀ i j, |B i j|^q ≤ K)
    (x : Fin n → ℝ) (y : Fin m → ℝ)
    (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1) :
    (∑ i, ∑ j, (B i j)^2*(x j)^2*(y i)^2) ≤ K := by
  let a : ℝ := q/(2-q)
  have hq := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have h2q : 0 < 2-q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have ha : 1 < a := by dsimp [a]; exact (lt_div_iff₀ h2q).mpr (by linarith)
  have ha0 : 0 < a := by linarith
  have hv : v = q/(q-1) := (Real.holderConjugate_iff_eq_conjExponent hq).mp hqv
  have hab : a.HolderConjugate (v/2) := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨ha,?_⟩
    rw [hv]
    dsimp [a]
    field_simp
    ring
  have H (j : Fin n) : (∑ i, |B i j|^(2*a))^(1/a) ≤ K := by
    have he : q*(1+a)=2*a := by dsimp [a]; field_simp; ring
    have hle (i : Fin m) : |B i j|^(2*a) ≤ |B i j|^q * K^a := by
      by_cases hzero : B i j=0
      · simp [hzero,Real.zero_rpow (show 2*a ≠ 0 by positivity),Real.zero_rpow hq0.ne']
      · rw [← he,Real.rpow_mul (abs_nonneg _),
          Real.rpow_add (Real.rpow_pos_of_pos (abs_pos.mpr hzero) _), Real.rpow_one]
        apply mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hcap i j) ha0.le)
          (Real.rpow_nonneg (abs_nonneg _) _)
    have Hs : (∑ i, |B i j|^(2*a)) ≤ K^a := by
      calc
        _ ≤ ∑ i, |B i j|^q*K^a := Finset.sum_le_sum fun i _ => hle i
        _ = (∑ i, |B i j|^q)*K^a := by rw [Finset.sum_mul]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (hcol j) (Real.rpow_nonneg hK.le a)
    have H' := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      Hs (one_div_nonneg.mpr ha0.le)
    rwa [← Real.rpow_mul hK.le,mul_one_div_cancel ha0.ne',Real.rpow_one] at H'
  apply matrix_weak_variance B (by linarith) (hpq.trans hq2.le) hab hK.le H x y hx
  convert hy using 1
  ring

/-- On each row band of W, the mask admits the exact energy cap required by
the rectangular lemma, derived directly from the weighted entry estimate. -/
theorem rankedFar_upper_energy {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) (col : Fin n → ℕ) (row : Fin m → ℕ)
    {p q v : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hqv : q.HolderConjugate v)
    (hcol : ∀ j, (∑ i, |A i j|^q) ≤ 1)
    (hc : ∀ j, c j < 2*(2:ℝ)^(col j))
    (hr : ∀ i, 16 ≤ r i → 16*(2:ℝ)^(row i) ≤ r i ∧ r i < 32*(2:ℝ)^(row i))
    (hw : ∀ i j, |A i j|^q ≤ 2*Real.exp (c j-r i))
    (k : ℕ) (x : Fin n → ℝ) (hx : ∑ j, |x j|^p ≤ 1) (y : rectangleDualBall m q) :
    (∑ i ∈ Finset.univ.filter (fun i => 16 ≤ r i ∧ row i = k),
        ∑ j, (rankedBlock_upperPart A r col i j)^2*(x j)^2*(y.val i)^2) ≤
          (2/(Real.exp (2*(2:ℝ)^k))^2)^2 := by
  classical
  let B : Fin m → Fin n → ℝ := fun i j => if 16 ≤ r i ∧ row i=k then rankedBlock_upperPart A r col i j else 0
  let L : ℝ := (2:ℝ)^k
  have hL : 0 < L := by dsimp [L]; positivity
  have hq := hp.trans_le hpq
  have hq0 : 0 < q := by linarith
  have hy : ∑ i, |y.val i|^v ≤ 1 := by
    rw [(Real.holderConjugate_iff_eq_conjExponent hq).mp hqv]
    simpa [show q ≠ 1 by linarith] using y.property
  have hmask : ∀ i j, |B i j|^q ≤ |A i j|^q := by
    intro i j
    by_cases h₁ : 16 ≤ r i ∧ row i=k <;> by_cases h₂ : 16*(2:ℝ)^(col j)≤r i <;>
      simp [B,rankedBlock_upperPart,h₁,h₂,Real.zero_rpow hq0.ne',Real.rpow_nonneg (abs_nonneg _) _]
  have hcap (i : Fin m) (j : Fin n) : |B i j|^q ≤ (2/(Real.exp (2*L))^2)^2 := by
    by_cases h₁ : 16 ≤ r i ∧ row i=k
    · by_cases h₂ : 16*(2:ℝ)^(col j) ≤ r i
      · have H := hr i h₁.1
        rw [h₁.2] at H
        have hj : col j ≤ k := by
          by_contra! hn
          have Hpow : (2:ℝ)^(k+1) ≤ 2^(col j) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [pow_succ] at Hpow
          linarith
        have Hpow : (2:ℝ)^(col j) ≤ L := pow_le_pow_right₀ (by norm_num) hj
        have Hsmall : c j-r i ≤ -8*L := by linarith [hc j]
        have Hexp := Real.exp_le_exp.mpr Hsmall
        calc
          _ = |A i j|^q := by simp [B,rankedBlock_upperPart,h₁,h₂]
          _ ≤ 2*Real.exp (c j-r i) := hw i j
          _ ≤ 4*Real.exp (-8*L) := by linarith [Real.exp_pos (-8*L)]
          _ = _ := by rw [div_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,show -8*L = -(8*L) by ring,Real.exp_neg,div_eq_mul_inv]; norm_num; ring_nf
      · simp [B,rankedBlock_upperPart,h₁,h₂,Real.zero_rpow hq0.ne',sq_nonneg]
    · simp [B,h₁,Real.zero_rpow hq0.ne',sq_nonneg]
  have H := rankedFar_energy_cap B hp hpq hq2 hqv (show 0 < (2/(Real.exp (2*L))^2)^2 by positivity)
    (fun j => (Finset.sum_le_sum (fun i _ => hmask i j)).trans (hcol j)) hcap x y.val hx hy
  rw [Finset.sum_filter]
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 16≤r i ∧ row i=k
  · simp [B,hi]
  · simp [B,hi]

#print axioms rankedFar_energy_cap
#print axioms rankedFar_upper_energy
end
end APSS

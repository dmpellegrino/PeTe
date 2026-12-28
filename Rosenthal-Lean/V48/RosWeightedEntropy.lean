import RosWeightedEntropyTail
open Finset
namespace RosWeighted
noncomputable section

def roundingEntropyConstant (p : ℝ) : ℝ :=
  (4+4/((p-2)/2))/(1-(2:ℝ)^((2-p)/2))

theorem rounding_entropy (R N : ℕ) (hR : 0 < R) (p M B : ℝ)
    (hp : 2 < p) (hM : 0 ≤ M) (hB : 0 < B) (l : ℕ → ℕ)
    (hl : ∀ j ∈ Ico R (R*2^N), (l j:ℝ) ≤ M*(j:ℝ)^(1-p)) :
    ∑ j ∈ Ico R (R*2^N), (l j:ℝ) *
      Real.log ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ) ≤
      roundingEntropyConstant p * M * (R:ℝ)^(2-p) := by
  let eps := (p-2)/2
  let s := 1-p+eps
  let C := 4+4/eps
  have heps : 0 < eps := by dsimp [eps]; linarith
  have hs : s < -1 := by dsimp [s,eps]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hRp : 0 < (R:ℝ)^eps := Real.rpow_pos_of_pos hr _
  have hf (j : ℕ) (hj : j ∈ Ico R (R*2^N)) :
      (l j:ℝ) * Real.log ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ) ≤
      (C*M/(R:ℝ)^eps)*(j:ℝ)^s := by
    have hjR : (R:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hj0 : 0 < (j:ℝ) := hr.trans_le hjR
    have hh := rounding_log_power B R j eps hB hr hjR heps
    calc
      _ ≤ (l j:ℝ) * (C*((j:ℝ)/R)^eps) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
      _ ≤ (M*(j:ℝ)^(1-p)) * (C*((j:ℝ)/R)^eps) :=
        mul_le_mul_of_nonneg_right (hl j hj) (by positivity)
      _ = _ := by
        rw [Real.div_rpow hj0.le hr.le]
        unfold s
        rw [Real.rpow_add hj0]
        ring
  calc
    _ ≤ ∑ j ∈ Ico R (R*2^N), (C*M/(R:ℝ)^eps)*(j:ℝ)^s := sum_le_sum hf
    _ = (C*M/(R:ℝ)^eps)*(∑ j ∈ Ico R (R*2^N), (j:ℝ)^s) := by rw [mul_sum]
    _ ≤ (C*M/(R:ℝ)^eps)*((R:ℝ)^(s+1)/(1-(2:ℝ)^(s+1))) :=
      mul_le_mul_of_nonneg_left (scaled_power_tail R hR s hs N) (by positivity)
    _ = _ := by
      have hse : s+1 = (2-p)/2 := by dsimp [s,eps]; ring
      have hse' : s+1 = (2-p)+eps := by dsimp [s]; ring
      rw [hse' ,Real.rpow_add hr, ← hse', hse]
      have hden : 0 < 1-(2:ℝ)^((2-p)/2) := by
        have h := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (show (2-p)/2<0 by linarith)
        linarith
      change C*M/(R:ℝ)^eps * ((R:ℝ)^(2-p)*(R:ℝ)^eps/(1-(2:ℝ)^((2-p)/2))) =
        (C/(1-(2:ℝ)^((2-p)/2)))*M*(R:ℝ)^(2-p)
      field_simp [ne_of_gt hRp,ne_of_gt hden]
      <;> ring

#print axioms rounding_entropy
end
end RosWeighted

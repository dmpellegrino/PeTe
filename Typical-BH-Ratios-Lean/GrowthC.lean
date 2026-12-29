import Height
import Full

namespace TypicalBH
open Filter Topology Real

lemma fullCardGrowth {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (n:ℝ)*(m+1)/2 ≤ ((full m n).card:ℝ) := by
  rw [full_card m n (by omega), div_le_iff₀ (by norm_num)]
  suffices n * (m+1) ≤ (m+n-1).choose m * 2 by exact_mod_cast this
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show m+2-1 = m+1 by omega, Nat.choose_succ_self_right, Nat.mul_comm]
  | succ n hn ih =>
    have h : m ≤ (m+n-1).choose (m-1) := by
      have h := Nat.choose_le_choose (m-1) (show m ≤ m+n-1 by omega)
      have hh := Nat.choose_succ_self_right (m-1)
      rw [show m-1+1 = m by omega] at hh
      exact hh.symm.le.trans h
    rw [show m+n.succ-1 = (m+n-1)+1 by omega,
      show (m+n-1+1).choose m = (m+n-1).choose (m-1) + (m+n-1).choose m by
        simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ m by omega)] using
          Nat.choose_succ_succ (m+n-1) (m-1), Nat.succ_mul]
    omega

lemma heightGrowth {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((n:ℝ)-1)/2 * log m ≤ height m n ∧ height m n ≤ n * log m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m := by linarith
  have hn0 : (0:ℝ) < n := by linarith
  have hu : (m:ℝ) + (m:ℝ)^2/n ≤ (m:ℝ)^2 := by
    have h := div_le_div_of_nonneg_left (sq_nonneg (m:ℝ)) (by norm_num : (0:ℝ) < 2) hn'
    nlinarith
  have h := log_le_log (by positivity) hu
  rw [log_pow] at h
  push_cast at h
  unfold height
  constructor
  · exact mul_le_mul_of_nonneg_left (log_le_log hm0 (le_add_of_nonneg_right
      (by positivity))) (by linarith)
  · refine (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ((n:ℝ)-1)/2)).trans ?_
    linarith [log_nonneg (by linarith : (1:ℝ) ≤ m)]

lemma fullHeightRatio {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ((m:ℝ)+1)/(2*log m) ≤ ((full m n).card:ℝ) / height m n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  obtain ⟨lo,hi⟩ := heightGrowth hm hn
  have hp := lt_of_lt_of_le (mul_pos (by linarith : 0 < ((n:ℝ)-1)/2) hl) lo
  rw [div_le_div_iff₀ (by positivity) hp]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m:ℝ)+1)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (fullCardGrowth hm hn)
    (by positivity : 0 ≤ 2*log m))
  ring

theorem fullHeightDiverges {d : ℕ → ℕ} (hd : ∀ᶠ m in atTop, 2 ≤ d m) :
    Tendsto (fun m => ((full m (d m)).card:ℝ) / height m (d m)) atTop atTop := by
  have ht : Tendsto (fun m : ℕ => √(m:ℝ)/4) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  apply tendsto_atTop_mono' _ _ ht
  filter_upwards [hd, eventually_ge_atTop 2] with m hn hm
  refine le_trans ?_ (fullHeightRatio hm hn)
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hm0)
  rw [log_sqrt hm0.le] at h
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_sqrt hm0.le, mul_le_mul_of_nonneg_left h (sqrt_nonneg (m:ℝ))]

#print axioms fullCardGrowth
#print axioms heightGrowth
#print axioms fullHeightRatio
#print axioms fullHeightDiverges
end TypicalBH


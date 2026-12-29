import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Filter Topology
namespace TypicalBH
private theorem rootPower {k : ℕ → ℕ}
    (hk : Tendsto (fun m => (k m : ℝ) / m) atTop (𝓝 1)) :
    Tendsto (fun m => ((4:ℝ)^k m) ^ (1/(2*(m:ℝ)))) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2:ℝ))).rpow hk (Or.inl (by norm_num))
  rw [Real.rpow_one] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  change (2:ℝ) ^ ((k m:ℝ)/m) = ((4:ℝ)^k m) ^ (1/(2*(m:ℝ)))
  rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  congr 1
  ring

theorem rootE {d : ℕ → ℕ} (hd : Tendsto (fun m => (d m:ℝ)/(m:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun m => (Nat.choose (m+d m-1) m : ℝ)^(1/(2*(m:ℝ)))) atTop (𝓝 2) := by
  have em := eventually_gt_atTop (0:ℕ)
  have ed : ∀ᶠ m in atTop, 2 ≤ d m := by
    filter_upwards [hd.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
      eventually_ge_atTop (4:ℕ)] with m h hm
    rw [lt_div_iff₀ (by positivity : 0 < (m:ℝ))] at h
    have h4 : (4:ℝ) ≤ m := by exact_mod_cast hm
    exact_mod_cast (show (2:ℝ) ≤ d m by linarith)
  have hm : Tendsto (fun m : ℕ => (m:ℝ)/m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [em] with m h
    exact (div_self (by positivity : (m:ℝ) ≠ 0)).symm
  have hd' : Tendsto (fun m => ((d m - 1 : ℕ):ℝ)/m) atTop (𝓝 1) := by
    have h := hd.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [ed] with m he
    simp only [Nat.cast_sub (show 1 ≤ d m by omega), Nat.cast_one, sub_div]
  let k := fun m => min m (d m - 1)
  let K := fun m => max m (d m - 1)
  have hlo : Tendsto (fun m => (k m:ℝ)/m) atTop (𝓝 1) := by
    have h := hm.min hd'
    rw [min_self] at h
    exact h.congr' (Eventually.of_forall fun m => by simp [k, min_div_div_right (Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have hup : Tendsto (fun m => (K m:ℝ)/m) atTop (𝓝 1) := by
    have h := hm.max hd'
    rw [max_self] at h
    exact h.congr' (Eventually.of_forall fun m => by simp [K, max_div_div_right (Nat.cast_nonneg m : (0:ℝ) ≤ m)])
  have hden : Tendsto (fun m : ℕ => (2*(m:ℝ))^(1/(2*(m:ℝ)))) atTop (𝓝 1) :=
    tendsto_rpow_div.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hl := (rootPower hlo).div hden (by norm_num)
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (rootPower hup) ?_ ?_
  · filter_upwards [em,ed] with m hm' he
    have hk : 0 < k m := by unfold k; omega
    have hc : Nat.centralBinom (k m) ≤ Nat.choose (m+d m-1) m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      apply le_trans (Nat.choose_le_choose (k m) (show 2*k m ≤ k m + m by unfold k; omega))
      rw [Nat.choose_symm_add]
      exact Nat.choose_le_choose m (by unfold k; omega)
    have hh := (Nat.four_pow_le_two_mul_self_mul_centralBinom _ hk).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (min_le_left m (d m-1))) hc)
    simp only [Pi.div_apply]
    rw [← Real.div_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hh
  · filter_upwards [ed] with m he
    have hh := (Nat.choose_le_choose m (show m+d m-1 ≤ 2*K m by unfold K; omega)).trans
      ((Nat.choose_le_centralBinom m (K m)).trans (Nat.centralBinom_le_four_pow _))
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact_mod_cast hh
#print axioms rootE
end TypicalBH


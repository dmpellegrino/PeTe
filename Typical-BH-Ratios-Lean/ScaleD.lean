import Full
import FixedRoot
namespace TypicalBH
open Filter Topology Real

theorem nearD {u v k ε : ℝ} (he : 0 < ε) (hu : 0 ≤ u)
    (hl : u ≤ v) (hh : v ≤ k*u) (hk : k ≤ 1 + min (ε/4) (1/2))
    (hs : |u^2-1| ≤ min (ε/4) (1/2)) : |v-1| ≤ ε := by
  let d := min (ε/4) (1/2)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1/2 := min_le_right _ _
  have hd2 : d ≤ ε/4 := min_le_left _ _
  obtain ⟨ha,hb⟩ := abs_le.mp hs
  have hu1 : u ≤ 1+d := by change u^2-1 ≤ d at hb; nlinarith
  have hu2 : 1-d ≤ u := by change -d ≤ u^2-1 at ha; nlinarith
  have hv : v ≤ (1+d)*(1+d) := hh.trans ((mul_le_mul_of_nonneg_right hk hu).trans
    (mul_le_mul_of_nonneg_left hu1 (by positivity)))
  exact abs_le.mpr ⟨by linarith,by nlinarith⟩

theorem sizeD {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => ((full m n).card:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards with m
  rw [full_card m _ (by omega)]
  exact (Nat.le_succ m).trans ((Nat.choose_succ_self_right m).symm.le.trans
    (Nat.choose_le_choose m (by omega)))

#print axioms nearD
#print axioms sizeD
end TypicalBH

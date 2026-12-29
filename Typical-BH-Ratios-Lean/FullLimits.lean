import Full
import Height
import RootE
import FixedRoot
import ScaleC
import TheoremB
namespace TypicalBH
open Filter Topology Real Radial
variable (d : ℕ → ℕ) [∀ m, NeZero (d m)]

theorem fullZero :
    (∀ᶠ m in atTop, 2 ≤ d m) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m => sphereTail (full m (d m)) m ε) atTop (𝓝 0) := by
  rw [← theoremB (d := d) (fun m => full m (d m)) (fun m _ a => mem_full.mp a.property)]
  constructor
  · intro h
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [h] with m hm
    rw [full_card m _ (NeZero.pos _)]
    exact (Nat.le_succ m).trans ((Nat.choose_succ_self_right m).symm.le.trans
      (Nat.choose_le_choose m (by omega)))
  · intro h
    filter_upwards [h.eventually (eventually_ge_atTop 2)] with m hm
    have hp := NeZero.pos (d m)
    by_contra! h1
    have h2 : d m = 1 := by omega
    simp [full_card m _ hp, h2] at hm

def normalizedFull (d : ℕ → ℕ) :=
  scaledLimit (d := d) (fun m => full m (d m))
    (fun m => √(height m (d m)) / (Nat.choose (m+d m-1) m : ℝ)^(1/(2*(m:ℝ)))) 1

theorem theoremEFromC (hd : Tendsto (fun m => (d m:ℝ)/(m:ℝ)) atTop (𝓝 1))
    (hc : normalizedFull d) :
    scaledLimit (d := d) (fun m => full m (d m)) (fun m => √((m:ℝ)*log m)) (2*√2) := by
  rw [show 2*√2 = 2 / √(1/2) by rw [Real.sqrt_div (by norm_num), Real.sqrt_one, div_div_eq_mul_div, div_one]]
  refine scaleByRoot (H := fun m => height m (d m)) (L := fun m => (m:ℝ)*log m)
    hc (rootE hd) (heightE hd) (by norm_num) (by norm_num) ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact mul_pos (by positivity) (log_pos (by exact_mod_cast hm))

theorem fixedFromC (n : ℕ) (hn : 2 ≤ n) (hc : normalizedFull (fun _ => n)) :
    scaledLimit (d := fun _ => n) (fun m => full m n) (fun m => √(log m))
      (1 / √((n:ℝ)-1)) := by
  have : NeZero n := ⟨by omega⟩
  refine scaleByRoot (H := fun m => height m n) (L := fun m => log m)
    hc (rootFixed n (by omega)) (heightFixed n (by omega)) one_pos
    (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))) ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  exact log_pos (by exact_mod_cast hm)
#print axioms fullZero
#print axioms theoremEFromC
#print axioms fixedFromC
end TypicalBH


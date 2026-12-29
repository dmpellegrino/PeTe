import Proposition65
import NumeratorC
namespace TypicalBH
open Filter Topology Real Radial Torus MeasureTheory
variable (d : ℕ → ℕ) [∀ m, NeZero (d m)]

theorem theoremCi (hd : ∀ᶠ m in atTop, 2 ≤ d m) : normalizedFull d := by
  apply normalizedFromSup d hd
  intro ε he
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  filter_upwards [hd,proposition65prob he (half_pos hδ)] with m hn hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) (hp _ hn)) (half_lt_self hδ)
  intro a ha
  exact le_of_lt (show ε < |denominatorC (height m (d m)) a - 1| from ha)

theorem theoremE (hd : Tendsto (fun m => (d m:ℝ)/(m:ℝ)) atTop (𝓝 1)) :
    scaledLimit (d := d) (fun m => full m (d m)) (fun m => √((m:ℝ)*log m)) (2*√2) := by
  apply theoremEFromC d hd
  apply theoremCi d
  filter_upwards [hd.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    eventually_ge_atTop (4 : ℕ)] with m h hm
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have h' := (lt_div_iff₀ (by linarith : 0 < (m:ℝ))).mp h
  exact_mod_cast (show (2:ℝ) ≤ d m by linarith)

theorem fixedC (n : ℕ) (hn : 2 ≤ n) :
    scaledLimit (d := fun _ => n) (fun m => full m n) (fun m => √(log m))
      (1 / √((n:ℝ)-1)) := by
  let _ : NeZero n := ⟨by omega⟩
  exact fixedFromC n hn (theoremCi (fun _ => n) (Eventually.of_forall (fun _ => hn)))

#print axioms theoremCi
#print axioms fixedC
#print axioms theoremE
end TypicalBH

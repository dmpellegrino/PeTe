import RosScale
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
namespace RosCost
open Real
lemma cost {n b m L : ℕ} {p w C : ℝ}
    (hp : 2 < p) (hn : 0 < n) (hw : 0 ≤ w) (hc : 1 ≤ C)
    (hb : 0 < b) (hm : m*b ≤ 2*n)
    (hb' : (b:ℝ) ≤ 2 * ((n:ℝ)*w^(1/(1/2-1/p))))
    (hl : (L:ℝ) ≤ C * (b:ℝ)^(p/2)) :
    ((⌈(b:ℝ)^(p/2-1)⌉₊ * m * L : ℕ):ℝ) ≤
    (4*C*2^(p-2)) * (w^(2*p)*(n:ℝ)^(p-1)) := by
  have h1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h2 := Real.one_le_rpow h1 (show 0 ≤ p/2-1 by linarith)
  have h3 : (⌈(b:ℝ)^(p/2-1)⌉₊ : ℝ) ≤ 2 * (b:ℝ)^(p/2-1) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (b:ℝ)^(p/2-1) by positivity)]
  have hm' : (m:ℝ)*b ≤ 2*n := by exact_mod_cast hm
  have hc0 : 0 < C := by linarith
  have hex : (b:ℝ)^(p/2-1)*(b:ℝ)^(p/2) = b*(b:ℝ)^(p-2) := by
    rw [← Real.rpow_add (by positivity), show p/2-1+p/2 = 1+(p-2) by ring,
        Real.rpow_add (by positivity),Real.rpow_one]
  push_cast
  calc
    _ ≤ 2 * (b:ℝ)^(p/2-1)*m*(C*(b:ℝ)^(p/2)) := by gcongr
    _ = 2*C*((m:ℝ)*b)*(b:ℝ)^(p-2) := by linear_combination 2*C*m*hex
    _ ≤ 2*C*(2*n)*(2*((n:ℝ)*w^(1/(1/2-1/p))))^(p-2) := by gcongr; linarith
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),
        ← RosScale.block_cost (by positivity : (0:ℝ)<n) hp hw]
      ring
end RosCost

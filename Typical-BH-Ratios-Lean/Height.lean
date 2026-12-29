import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TypicalBH
open Filter Topology Real

noncomputable def height (m n : ℕ) : ℝ :=
  ((n:ℝ)-1)/2 * Real.log ((m:ℝ)+(m:ℝ)^2/n)

private lemma heightLogError {f : ℕ → ℝ} {l : ℝ}
    (hf : Tendsto f atTop (𝓝 l)) (hl : 0 < l) :
    Tendsto (fun m : ℕ => log (f m) / log m) atTop (𝓝 0) :=
  (hf.log hl.ne').div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem heightE {d : ℕ → ℕ}
    (hd : Tendsto (fun m => (d m:ℝ)/(m:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun m => height m (d m) / ((m:ℝ)*Real.log m)) atTop (𝓝 (1/2)) := by
  have h0 : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := (hd.sub h0).div_const 2
  have h2 := heightLogError (hd.inv₀ one_ne_zero |>.const_add 1) (by norm_num)
  have h3 := h1.mul (h2.const_add 1)
  rw [sub_zero, add_zero, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1, hd.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with m hm hp
  have hm1 : (1:ℝ) < m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hd0 : (0:ℝ) < d m := by
    have h : 0 < (d m:ℝ)/m := hp
    rwa [lt_div_iff₀ hm0, zero_mul] at h
  have hl := log_pos hm1
  change ((d m:ℝ)/m - 1/m)/2 * (1 + log (1 + ((d m:ℝ)/m)⁻¹)/log m) = _
  unfold height
  rw [show (m:ℝ)+(m:ℝ)^2/(d m:ℝ) = (m:ℝ)*(1+((d m:ℝ)/m)⁻¹) by field_simp,
    log_mul hm0.ne' (by positivity)]
  field_simp

theorem heightFixed (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m => height m n / Real.log m) atTop (𝓝 ((n:ℝ)-1)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 := heightLogError (h0.add_const (1/(n:ℝ))) (by rw [zero_add]; positivity)
  have h2 := (h1.const_add 2).const_mul (((n:ℝ)-1)/2)
  rw [add_zero, div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with m hm
  have hm1 : (1:ℝ) < m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hl := log_pos hm1
  change ((n:ℝ)-1)/2 * (2 + log (1/(m:ℝ)+1/(n:ℝ))/log m) = _
  unfold height
  rw [show (m:ℝ)+(m:ℝ)^2/n = (m:ℝ)^2 * (1/(m:ℝ)+1/(n:ℝ)) by field_simp,
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  field_simp

#print axioms heightE
#print axioms heightFixed
end TypicalBH


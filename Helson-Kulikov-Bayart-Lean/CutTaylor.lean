import CubicCut

noncomputable section
namespace Helson
open scoped Real

theorem cut_taylor (t x y : ℝ) :
    cutG t y - cutG t x ≤ max (x-t) 0 * (y-x) + (y-x)^2/2 := by
  unfold cutG
  rcases le_total (y-t) 0 with hy|hy
  · rw [max_eq_right hy]
    linarith only [sq_nonneg (max (x-t) 0 + (y-x))]
  · rw [max_eq_left hy]
    have hm : y-t ≤ max (x-t) 0 + (y-x) := by linarith only [le_max_left (x-t) 0]
    linarith only [pow_le_pow_left₀ hy hm 2]

theorem cut_local {t V g δ H W r : ℝ}
    (hv : 0 ≤ V) (hd : 0 ≤ δ) (hw : 0 ≤ W) (hu : W ≤ 2*(1/π))
    (hg : g ≤ 1 - δ/2 + H) (he : (V*g-V)^2 ≤ δ*r^2/1024) :
    δ/2 * (max (V-t) 0 * V * W) ≤ (cutG t V - cutG t (V*g))*W +
      (max (V-t) 0 * V * W)*H + δ*r^2/1024*(1/π) := by
  have ha := mul_le_mul_of_nonneg_right (cut_taylor t V (V*g)) hw
  have hb := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (mul_nonneg (le_max_right (V-t) 0) hv) hw)
  have hc := mul_le_mul he hu hw (by positivity)
  linarith only [ha, hb, hc]

#print axioms cut_taylor
#print axioms cut_local
end Helson

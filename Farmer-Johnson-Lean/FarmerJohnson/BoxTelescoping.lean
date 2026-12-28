import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Finite-step Jensen estimate used to prove the continuous box
bound without invoking a fundamental theorem along coordinate lines. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.BoxTelescoping
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def diff (g : E → ℝ) (v : E) (t : ℝ) (x : E) : ℝ :=
  g (x+t • v)-g x

def slope (g : E → ℝ) (v : E) (t : ℝ) (x : E) : ℝ :=
  (diff g v t x)/t

theorem diff_step_sum (g : E → ℝ) (v : E) (t : ℝ) (x : E) (n : ℕ) :
    diff g v ((n:ℝ)*t) x =
      ∑ k ∈ Finset.range n, diff g v t (x+((k:ℝ)*t) • v) := by
  unfold diff
  have hs (k : ℕ) :
      x+((k:ℝ)*t) • v+t • v = x+(((k+1:ℕ):ℝ)*t) • v := by
    rw [add_assoc, ← add_smul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  simp only [hs]
  have H := Finset.sum_range_sub (fun k : ℕ => g (x+((k:ℝ)*t) • v)) n
  simpa only [Nat.cast_zero, zero_mul, zero_smul, add_zero] using H.symm

theorem diff_powered_le (g : E → ℝ) (v : E) (t p : ℝ) (hp : 1≤p) (x : E) (n : ℕ) :
    |diff g v ((n:ℝ)*t) x|^p ≤
      (n:ℝ)^(p-1) * ∑ k ∈ Finset.range n, |diff g v t (x+((k:ℝ)*t) • v)|^p := by
  rw [diff_step_sum]
  refine (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by linarith)).trans ?_
  simpa using Real.rpow_sum_le_const_mul_sum_rpow (Finset.range n)
    (fun k => diff g v t (x+((k:ℝ)*t) • v)) hp

theorem slope_bound (g : E → ℝ) (hg : LipschitzWith 1 g) (v : E)
    (hv : ‖v‖≤1) (t : ℝ) (ht : 0<t) (x : E) : |slope g v t x|≤1 := by
  unfold slope diff
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]
  have h := hg.dist_le_mul (x+t • v) x
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
  exact h.trans (by nlinarith)

theorem normalized_diff_powered_le (g : E → ℝ) (v : E) (h p : ℝ) (hh : 0<h)
    (hp : 1≤p) (x : E) (n : ℕ) (hn : 0<n) :
    |diff g v h x|^p ≤ h^p/(n:ℝ) *
      ∑ k ∈ Finset.range n, |slope g v (h/n) (x+((k:ℝ)*(h/n)) • v)|^p := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 0<h/(n:ℝ) := div_pos hh hn'
  have hnt : (n:ℝ)*(h/n)=h := by field_simp
  have H := diff_powered_le g v (h/n) p hp x n
  rw [hnt] at H
  apply H.trans_eq
  have Hpt (y : E) : |diff g v (h/n) y|^p =
      (h/n)^p * |slope g v (h/n) y|^p := by
    unfold slope
    rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ht p)]
  simp_rw [Hpt, ← Finset.mul_sum]
  rw [← mul_assoc, Real.div_rpow hh.le hn'.le]
  have he : (n:ℝ)^(p-1)/(n:ℝ)^p = 1/(n:ℝ) := by
    rw [← Real.rpow_sub hn', show p-1-p = -1 by ring, Real.rpow_neg hn'.le, Real.rpow_one, one_div]
  rw [show (n:ℝ)^(p-1)*(h^p/(n:ℝ)^p) = h^p*((n:ℝ)^(p-1)/(n:ℝ)^p) by ring, he]
  ring

end FarmerJohnson.BoxTelescoping
#print axioms FarmerJohnson.BoxTelescoping.diff_step_sum
#print axioms FarmerJohnson.BoxTelescoping.diff_powered_le
#print axioms FarmerJohnson.BoxTelescoping.slope_bound
#print axioms FarmerJohnson.BoxTelescoping.normalized_diff_powered_le

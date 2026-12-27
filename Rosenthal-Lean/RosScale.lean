import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Dimension.Constructions
namespace RosScale
open Real
theorem lower {N n A B c : ℝ} (hn : 0 ≤ n) (hN : 0 ≤ N) (hc : 0 < c) (hr : n ≤ N)
    (hjs : c * min B A ≤ N) :
    min 1 c / 2 * min A (n + B) ≤ N := by
  have h : min A (n+B) ≤ n + min B A := by
    rw [min_comm B A, min_def A B]
    split
    ·
      linarith [min_le_left A (n+B)]
    · exact min_le_right _ _
  have h₁ : min 1 c * n ≤ N := (mul_le_of_le_one_left hn (min_le_left _ _)).trans hr
  have h₂ : min 1 c * min B A ≤ N := by
    rcases le_total 0 (min B A) with h0|h0
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) h0).trans hjs
    · exact (mul_nonpos_of_nonneg_of_nonpos (le_min zero_le_one hc.le) h0).trans hN
  linarith [mul_le_mul_of_nonneg_left h (le_min zero_le_one hc.le)]

theorem dimension_lower {𝕂 : Type} [Field 𝕂] {n N : ℕ}
    (T : (Fin n → 𝕂) →ₗ[𝕂] (Fin N → 𝕂)) (hi : Function.Injective T)
    {p w c : ℝ} (hc : 0 < c)
    (hjs : c * min (w^(2*p) * (n:ℝ)^(p-1)) ((n:ℝ)^(p/2)) ≤ N) :
    min 1 c / 2 * min ((n:ℝ)^(p/2)) (n + w^(2*p) * (n:ℝ)^(p-1)) ≤ N := by
  have hr : n ≤ N := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hi
  exact lower (Nat.cast_nonneg _) (Nat.cast_nonneg _) hc (by exact_mod_cast hr) hjs

theorem threshold {n p w : ℝ} (hn : 0 < n) (hp : 2 < p)
    (hw : n ^ (-(1/2 - 1/p)/2) ≤ w) :
    n^(p/2) ≤ w^(2*p)*n^(p-1) := by
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hn.le _) hw (show 0 ≤ 2*p by linarith)
  have he : -(1/2 - 1/p)/2*(2*p)+(p-1) = p/2 := by
    have h0 : p ≠ 0 := by linarith
    field_simp
    ring
  have k := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hn.le (p-1))
  rwa [← Real.rpow_mul hn.le, ← Real.rpow_add hn, he] at k

theorem block_cost {n p w : ℝ} (hn : 0 < n) (hp : 2 < p) (hw : 0 ≤ w) :
    n * (n * w^(1/(1/2-1/p)))^(p-2) = w^(2*p)*n^(p-1) := by
  have h0 : p ≠ 0 := by linarith
  have ha : 1/2-1/p ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_div_iff₀ (by linarith : 0 < p) (by norm_num : (0:ℝ)<2)]
    linarith
  have he : 1/(1/2-1/p)*(p-2) = 2*p := by
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    field_simp
  rw [Real.mul_rpow hn.le (Real.rpow_nonneg hw _), ← Real.rpow_mul hw, he,
    show p-1 = 1+(p-2) by ring, Real.rpow_add hn, Real.rpow_one]
  ring
theorem weight {n p w : ℝ} (hn : 0 < n) (hp : 2 < p) (hw : 0 ≤ w) :
    (n * w^(1/(1/2-1/p)) / n)^(p/2-1) = w^p := by
  have h0 : p ≠ 0 := by linarith
  have ha : 1/2-1/p ≠ 0 := by
    apply ne_of_gt
    rw [sub_pos, div_lt_div_iff₀ (by linarith : 0 < p) (by norm_num : (0:ℝ)<2)]
    linarith
  have he : 1/(1/2-1/p)*(p/2-1) = p := by
    rw [div_mul_eq_mul_div, div_eq_iff ha]
    field_simp
    ring
  rw [mul_div_cancel_left₀ _ hn.ne', ← Real.rpow_mul hw, he]
end RosScale

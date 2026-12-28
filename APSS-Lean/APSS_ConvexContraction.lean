module
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators
open Set

namespace APSS

/-- Two-variable weak majorization for a convex increasing function.
This is the additional ingredient needed to extend FoML's first-moment
contraction proof to arbitrary convex increasing moments. -/
theorem convex_pair_le_of_sum_max (G : ℝ → ℝ) (hG : ConvexOn ℝ univ G)
    (hmono : Monotone G) (a b c d : ℝ)
    (hs : a + b ≤ c + d) (ha : a ≤ max c d) (hb : b ≤ max c d) :
    G a + G b ≤ G c + G d := by
  have aux : ∀ x y u v : ℝ, x + y ≤ u + v → x ≤ u → y ≤ u → v ≤ u →
      G x + G y ≤ G u + G v := by
    intro x y u v hsum hx hy hv
    by_cases hxd : x ≤ v
    · exact add_le_add (hmono hxd) (hmono hy) |>.trans (by rw [add_comm])
    by_cases hyd : y ≤ v
    · exact add_le_add (hmono hx) (hmono hyd)
    have huv : 0 < u - v := sub_pos.mpr (lt_of_lt_of_le (lt_of_not_ge hxd) hx)
    let t := (x-v)/(u-v)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (le_of_not_ge hxd)) huv.le
    have ht1 : t ≤ 1 := (div_le_iff₀ huv).2 (by linarith)
    have htEq : t * (u-v) = x-v := div_mul_cancel₀ _ huv.ne'
    have hxEq : t*u + (1-t)*v = x := by nlinarith [htEq]
    have hyEq : (1-t)*u+t*v = u+v-x := by nlinarith [htEq]
    have hjx := hG.2 (mem_univ u) (mem_univ v) ht (sub_nonneg.mpr ht1)
      (by ring : t + (1-t) = 1)
    have hjy := hG.2 (mem_univ u) (mem_univ v) (sub_nonneg.mpr ht1) ht
      (by ring : (1-t) + t = 1)
    simp only [smul_eq_mul, hxEq, hyEq] at hjx hjy
    have hyy := hmono (show y ≤ u+v-x by linarith)
    linarith
  by_cases h : d ≤ c
  · rw [max_eq_left h] at ha hb
    exact aux a b c d hs ha hb h
  · have h' := le_of_not_ge h
    rw [max_eq_right h'] at ha hb
    rw [add_comm (G c)]
    exact aux a b d c (by linarith) ha hb h'

/-- One-coordinate replacement at a finite supremum, with a convex increasing
outer function. This is the finite form of the Talagrand contraction step. -/
theorem convex_two_sup_contraction {H : Type*} [Fintype H] [Nonempty H]
    (A x : H → ℝ) (φ G : ℝ → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hφ0 : φ 0 = 0) (hφ : ∀ u v, |φ u - φ v| ≤ L * |u-v|)
    (hG : ConvexOn ℝ univ G) (hmono : Monotone G) :
    G (⨆ h, A h + φ (x h)) + G (⨆ h, A h - φ (x h)) ≤
      G (⨆ h, A h + L*x h) + G (⨆ h, A h - L*x h) := by
  apply convex_pair_le_of_sum_max G hG hmono
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun h => A h + φ (x h))
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun h => A h - φ (x h))
    rw [← hi, ← hj]
    have hd := (le_abs_self (φ (x i)-φ (x j))).trans (hφ (x i) (x j))
    by_cases hij : x j ≤ x i
    · rw [abs_of_nonneg (sub_nonneg.mpr hij)] at hd
      have h1 := le_ciSup ((Set.finite_range (fun h => A h + L*x h)).bddAbove) i
      have h2 := le_ciSup ((Set.finite_range (fun h => A h - L*x h)).bddAbove) j
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hij))] at hd
      have h1 := le_ciSup ((Set.finite_range (fun h => A h + L*x h)).bddAbove) j
      have h2 := le_ciSup ((Set.finite_range (fun h => A h - L*x h)).bddAbove) i
      linarith
  · apply ciSup_le
    intro i
    have hh := hφ (x i) 0
    rw [hφ0, sub_zero, sub_zero] at hh
    have h1 := le_ciSup ((Set.finite_range (fun h => A h + L*x h)).bddAbove) i
    have h2 := le_ciSup ((Set.finite_range (fun h => A h - L*x h)).bddAbove) i
    by_cases hx : 0 ≤ x i
    · rw [abs_of_nonneg hx] at hh
      exact (show A i + φ (x i) ≤ A i + L*x i by linarith [le_abs_self (φ (x i))]).trans
        (h1.trans (le_max_left _ _))
    · rw [abs_of_nonpos (le_of_not_ge hx)] at hh
      exact (show A i + φ (x i) ≤ A i - L*x i by linarith [le_abs_self (φ (x i))]).trans
        (h2.trans (le_max_right _ _))
  · apply ciSup_le
    intro i
    have hh := hφ (x i) 0
    rw [hφ0, sub_zero, sub_zero] at hh
    have h1 := le_ciSup ((Set.finite_range (fun h => A h + L*x h)).bddAbove) i
    have h2 := le_ciSup ((Set.finite_range (fun h => A h - L*x h)).bddAbove) i
    by_cases hx : 0 ≤ x i
    · rw [abs_of_nonneg hx] at hh
      exact (show A i - φ (x i) ≤ A i + L*x i by linarith [neg_le_abs (φ (x i))]).trans
        (h1.trans (le_max_left _ _))
    · rw [abs_of_nonpos (le_of_not_ge hx)] at hh
      exact (show A i - φ (x i) ≤ A i - L*x i by linarith [neg_le_abs (φ (x i))]).trans
        (h2.trans (le_max_right _ _))

#print axioms convex_pair_le_of_sum_max
#print axioms convex_two_sup_contraction
end APSS

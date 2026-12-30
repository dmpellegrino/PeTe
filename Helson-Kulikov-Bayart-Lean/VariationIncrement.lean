import MonotoneIntegral

noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

/-- A dual estimate at each level suffices. No absolute continuity of V is needed. -/
theorem variation_increment {V q : ℝ → ℝ} {R A B : ℝ} (hr : 0 < R)
    (hm : Monotone V) (h0 : 0 ≤ V 0) (hb : V R ≤ B) (_hn : 0 ≤ B)
    (hi : IntegrableOn q (Ioc 0 R) volume) (hq : ∀ t, 0 ≤ q t)
    (ha : (∫ t in Ioc 0 R, q t) = A)
    (hd : ∀ᵐ t : ℝ, 0 < t → Real.sqrt (4*π) * q t ≤ deriv V t * Real.sqrt A) :
    4*π*A ≤ B^2 := by
  let c := Real.sqrt A
  let b := Real.sqrt (4*π)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hp : 0 ≤ b := Real.sqrt_nonneg _
  have hm' : MonotoneOn (fun t => V t * c) (Icc 0 R) :=
    fun _ _ _ _ he => mul_le_mul_of_nonneg_right (hm he) hc
  have hl : (∫ t in Ioc 0 R, b * q t) ≤ V R * c - V 0 * c := by
    apply monotone_increment hr hm' (hi.const_mul b) (fun t _ => mul_nonneg hp (hq t))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hm.ae_differentiableAt,
      ae_restrict_of_ae hd] with t ht hdt he
    exact ⟨_, hdt.hasDerivAt.mul_const c, he ht.1⟩
  rw [integral_const_mul, ha] at hl
  rcases lt_or_ge 0 A with hA|hA
  · have he : c^2 = A := Real.sq_sqrt hA.le
    have hj : b*c ≤ B := by
      apply le_of_mul_le_mul_right _ (show 0 < c from Real.sqrt_pos.mpr hA)
      rw [mul_assoc, ← sq, he]
      exact (hl.trans (sub_le_self _ (mul_nonneg h0 hc))).trans (mul_le_mul_of_nonneg_right hb hc)
    have h := pow_le_pow_left₀ (mul_nonneg hp hc) hj 2
    rw [mul_pow, he, show b^2 = 4*π from Real.sq_sqrt (by positivity)] at h
    exact h
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hA).trans (sq_nonneg _)

#print axioms variation_increment
end Helson

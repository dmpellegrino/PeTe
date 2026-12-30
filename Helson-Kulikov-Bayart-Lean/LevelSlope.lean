import MonotoneIntegral
import ClosedTailOrder
import RescaleLevels

noncomputable section
namespace Helson
open MeasureTheory Set

variable {p x y : ℝ}

theorem log_integral_lower (hp : 1 < p) (hx : 0 < x) (hxy : x < y)
    (m : ℝ → ℝ) (hm : AntitoneOn m (Ioi 0)) (hn : ∀ t, 0 ≤ m t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo x y), ∃ d : ℝ, HasDerivAt m d t ∧
      1 + m t ≤ -d * (p*t)) :
    y^(1/p) * (1+m y) ≤ x^(1/p) * (1+m x) := by
  let F := fun t => -Real.log (1+m t)
  let g := fun t : ℝ => 1 / (p*t)
  have hp' : 0 < p := by linarith
  have h1 : MonotoneOn F (Icc x y) := by
    intro a ha b hb hab
    exact neg_le_neg (Real.log_le_log (by linarith [hn b])
      (add_le_add le_rfl (hm (hx.trans_le ha.1) (hx.trans_le hb.1) hab)))
  have cg : ContinuousOn g (Icc x y) := by
    apply continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    intro t ht
    exact (mul_pos hp' (hx.trans_le ht.1)).ne'
  have ig : IntegrableOn g (Ioc x y) :=
    (cg.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hg (t : ℝ) (ht : t ∈ Ioc x y) : 0 ≤ g t :=
    (one_div_pos.mpr (mul_pos hp' (hx.trans ht.1))).le
  have hd' : ∀ᵐ t ∂volume.restrict (Ioo x y), ∃ d : ℝ, HasDerivAt F d t ∧ g t ≤ d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hd] with t ht he
    obtain ⟨d,dh,h⟩ := he
    have hn' : 0 < 1+m t := by linarith [hn t]
    refine ⟨_, ((dh.const_add 1).log hn'.ne').neg, ?_⟩
    change 1/(p*t) ≤ -(d / (1+m t))
    rw [← neg_div, div_le_div_iff₀ (mul_pos hp' (hx.trans ht.1)) hn', one_mul]
    exact h
  have h := monotone_increment hxy h1 ig hg hd'
  have hder (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun u => Real.log u / p) (g t) t := by
    convert (Real.hasDerivAt_log (hx.trans_le ht.1).ne').div_const p using 1
    unfold g
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hi : IntervalIntegrable g volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy.le).mpr ig
  rw [← intervalIntegral.integral_of_le hxy.le, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hder t (by rwa [uIcc_of_le hxy.le] at ht)) hi] at h
  have hy := hx.trans hxy
  have h0 : 0 < 1+m x := by linarith [hn x]
  have h2 : 0 < 1+m y := by linarith [hn y]
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) h2.ne',
    Real.log_mul (by positivity) h0.ne', Real.log_rpow hy, Real.log_rpow hx]
  unfold F at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

#print axioms log_integral_lower
end Helson

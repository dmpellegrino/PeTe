import CrossCompare

noncomputable section
namespace Helson
open MeasureTheory Set

theorem slope_integrable {d : ℝ → ℝ} (hi : IntegrableOn d (Ioc (0:ℝ) 1))
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => max (x-t) 0 * d x) (Ioc (0:ℝ) 1) := by
  apply Integrable.bdd_mul' (show Integrable d (volume.restrict (Ioc (0:ℝ) 1)) from hi)
    (c := 1) (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ ht.le).trans hx.2) zero_le_one

/-- Tangency at b exp(−1/(q+1)) gives the sharp factor without translating
the positive part of the distribution. -/
theorem cross_integral {q : ℝ} {d : ℝ → ℝ}
    (hq : -1 < q) (ho : TailOrder q d)
    (hi : IntegrableOn d (Ioc (0:ℝ) 1))
    (hl : IntegrableOn (fun x => Real.log x*d x) (Ioc (0:ℝ) 1))
    (he : (∫ x in Ioc (0:ℝ) 1, d x) = 0)
    {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioc (0:ℝ) 1, Real.log x*d x) ≤
      1/(q+1) * (∫ x in Ioc (0:ℝ) 1, max (x-t) 0*d x) := by
  by_cases hne : ∃ x ∈ Ioc (0:ℝ) 1, 0 < d x
  · obtain ⟨b,hb,hd,hu⟩ := cross_at ho hne
    obtain ⟨K,hK⟩ := cross_point hq ho hb hd hu ht
    have h0 : IntegrableOn (fun y => K * balanceWeight q b y) (Ioc (0:ℝ) b) :=
      (balance_integrable hq hb.1 hb.2).const_mul _
    have hi' := (h0.integrable_indicator measurableSet_Ioc).integrableOn (s := Ioc (0:ℝ) 1)
    have is' := slope_integrable hi ht
    unfold IntegrableOn at hi hl is'
    have h1 := (hi.const_mul (Real.log b - 1/(q+1))).sub hl
    have h2 := is'.const_mul (1/(q+1))
    have hx : IntegrableOn (crossExpr q b t d) (Ioc (0:ℝ) 1) := h1.add h2
    have h := integral_mono_ae hi' hx ((ae_restrict_mem measurableSet_Ioc).mono hK)
    have hh : Ioc (0:ℝ) 1 ∩ Ioc 0 b = Ioc 0 b := inter_eq_self_of_subset_right
      (Ioc_subset_Ioc le_rfl hb.2)
    rw [setIntegral_indicator measurableSet_Ioc, hh, integral_const_mul,
      balance_zero hq hb.1 hb.2, mul_zero] at h
    unfold crossExpr at h
    have h1' : IntegrableOn (fun x => (Real.log b-1/(q+1))*d x - Real.log x*d x)
        (Ioc (0:ℝ) 1) := h1
    rw [integral_add h1' h2, integral_sub (hi.const_mul _) hl,
      integral_const_mul, integral_const_mul, he, mul_zero] at h
    linarith only [h]
  · have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] -d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact neg_nonneg.mpr (le_of_not_gt fun h => hne ⟨x,hx,h⟩)
    unfold IntegrableOn at hi
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp (by simp only [Pi.neg_apply, integral_neg, he, neg_zero])
    have hu (w : ℝ → ℝ) : (∫ x in Ioc (0:ℝ) 1, w x*d x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      change -d x = 0 at hx
      exact mul_eq_zero_of_right _ (neg_eq_zero.mp hx)
    rw [hu Real.log, hu (fun x => max (x-t) 0), mul_zero]

#print axioms slope_integrable
#print axioms cross_integral
end Helson

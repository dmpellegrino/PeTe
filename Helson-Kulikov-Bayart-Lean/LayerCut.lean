import LayerMass

noncomputable section
namespace Helson
open MeasureTheory Set

theorem cut_interval {u : ℂ → ℝ} {z : ℂ} (hu : u z ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ x in Ioc (0:ℝ) 1, max (x-t) 0 * layers u z x) = cutG t (u z) * tauWeight z := by
  have he (x : ℝ) : max (x-t) 0 * layers u z x =
      (Ioo t (u z)).indicator (fun y => (y-t)*tauWeight z) x := by
    by_cases h : x < u z
    · by_cases h' : t < x
      · simp [indicator, layers, h, h', max_eq_left (sub_nonneg.mpr h'.le)]
      · simp [indicator, layers, h, h', max_eq_right (sub_nonpos.mpr (le_of_not_gt h'))]
    · simp [indicator, layers, h]
  have hs : Ioo t (u z) ⊆ Ioc (0:ℝ) 1 :=
    fun _ hx => ⟨ht.1.trans hx.1, hx.2.le.trans hu.2⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_self_of_subset_right hs,
    integral_mul_const]
  rcases le_total t (u z) with h|h
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) t, integral_id,
      sub_self, cutG, max_eq_left (sub_nonneg.mpr h)]
    norm_num
  · simp [Ioo_eq_empty_of_le h, cutG, max_eq_right (sub_nonpos.mpr h)]

theorem layer_cut {u : ℂ → ℝ} (mu : Measurable u)
    (hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    Integrable (fun z => cutG t (u z) * tauWeight z) diskArea ∧
    (∫ x in Ioc 0 1, max (x-t) 0 * layerTail u x) = ∫ z, cutG t (u z) * tauWeight z ∂diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let m := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let F (z : ℂ) (x : ℝ) := max (x-t) 0 * layers u z x
  have hi : Integrable (Function.uncurry F) (diskArea.prod m) := by
    apply (layers_integrable mu hu iu).bdd_mul' (c := 1) (f := fun a => max (a.2-t) 0)
    · apply Measurable.aestronglyMeasurable
      fun_prop
    have hx : ∀ᵐ a ∂diskArea.prod m, a.2 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hx] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ ht.1.le).trans ha.2) zero_le_one
  have he : (fun z => ∫ x, F z x ∂m) =ᵐ[diskArea] (fun z => cutG t (u z) * tauWeight z) := by
    filter_upwards [hu] with z hz
    exact cut_interval hz ht
  refine ⟨hi.integral_prod_left.congr he, ?_⟩
  refine Eq.trans ?_ ((integral_integral_swap hi).symm.trans (integral_congr_ae he))
  apply integral_congr_ae
  filter_upwards with x
  exact (integral_const_mul (max (x-t) 0) (fun z => layers u z x)).symm

#print axioms cut_interval
#print axioms layer_cut
end Helson

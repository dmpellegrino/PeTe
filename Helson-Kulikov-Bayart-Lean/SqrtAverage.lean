import ProductLog

noncomputable section
namespace Helson
open MeasureTheory Filter

theorem sqrt_average {n : ℕ} {p : ℝ} (hp : 1 < p) (v : ℂ → (Fin n → ℂ) → ℝ)
    (mv : Measurable (Function.uncurry v))
    (cv : ContinuousOn (Function.uncurry v)
      ((Metric.closedBall 0 1) ×ˢ (Metric.closedBall 0 1)))
    (hv : ∀ z y, 0 ≤ v z y) (h : ∀ y, v 0 y ≤ ∫ z, v z y ∂bergman p) :
    Real.sqrt (∫ y, (v 0 y)^2 ∂bergmanLaw n p) ≤
      ∫ z, Real.sqrt (∫ y, (v z y)^2 ∂bergmanLaw n p) ∂bergman p := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:ℂ) 1).prod
    (isCompact_closedBall (0 : Fin n → ℂ) 1)).bddAbove_image cv.norm
  have hy : ∀ᵐ y ∂bergmanLaw n p, ‖y‖ ≤ 1 := by
    filter_upwards [interior_ae n hp] with y hy
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hy i).le
  have hb {z : ℂ} {y : Fin n → ℂ} (hz : ‖z‖ ≤ 1) (hy' : ‖y‖ ≤ 1) : ‖v z y‖ ≤ C :=
    hC ⟨(z,y), ⟨by rwa [Metric.mem_closedBall, dist_zero_right],
      by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
  have mv' (z : ℂ) : Measurable (v z) :=
    mv.comp (measurable_const.prodMk measurable_id)
  have hl (z : ℂ) (hz : ‖z‖ ≤ 1) : MemLp (v z) 2 (bergmanLaw n p) :=
    MemLp.of_bound (mv' z).aestronglyMeasurable C (hy.mono fun _ => hb hz)
  have hz' : ‖(0:ℂ)‖ ≤ 1 := by simp
  have ip : Integrable (Function.uncurry (fun z y => v 0 y*v z y))
      ((bergman p).prod (bergmanLaw n p)) := by
    apply (integrable_const (C*C)).mono' (((mv' 0).comp measurable_snd).mul mv).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (disk_ae p),
      Measure.quasiMeasurePreserving_snd.ae hy] with zy hz hy'
    change ‖v 0 zy.2 * v zy.1 zy.2‖ ≤ C*C
    rw [norm_mul]
    exact mul_le_mul (hb hz' hy') (hb hz hy') (norm_nonneg _) ((norm_nonneg _).trans (hb hz' hy'))
  let U := fun z => ∫ y, (v z y)^2 ∂bergmanLaw n p
  have mu : Measurable U := ((mv.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right').measurable
  have iu : Integrable (fun z => Real.sqrt (U z)) (bergman p) := by
    apply (integrable_const (Real.sqrt (C^2))).mono' mu.sqrt.aestronglyMeasurable
    filter_upwards [disk_ae p] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    have hU : U z ≤ ∫ _ : Fin n → ℂ, C^2 ∂bergmanLaw n p := by
      apply integral_mono_ae (hl z hz).integrable_sq (integrable_const _)
      filter_upwards [hy] with y hy'
      exact pow_le_pow_left₀ (hv z y) ((le_abs_self (v z y)).trans (hb hz hy')) 2
    simpa using hU
  have hA : U 0 ≤ Real.sqrt (U 0) * ∫ z, Real.sqrt (U z) ∂bergman p := by
    rw [← integral_const_mul]
    calc
      _ ≤ ∫ y, ∫ z, v 0 y*v z y ∂bergman p ∂bergmanLaw n p := by
        apply integral_mono (hl 0 hz').integrable_sq ip.integral_prod_right
        intro y
        change (v 0 y)^2 ≤ ∫ z, v 0 y * v z y ∂bergman p
        rw [sq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h y) (hv 0 y)
      _ = ∫ z, ∫ y, v 0 y*v z y ∂bergmanLaw n p ∂bergman p :=
        (integral_integral_swap ip).symm
      _ ≤ _ := by
        apply integral_mono_ae ip.integral_prod_left (iu.const_mul _)
        filter_upwards [disk_ae p] with z hz
        have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
        have hs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := bergmanLaw n p) hc
          (f := v 0) (g := v z) (Eventually.of_forall (hv 0)) (Eventually.of_forall (hv z))
          (by simpa using hl 0 hz') (by simpa using hl z hz)
        simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hs
        exact hs
  rcases (Real.sqrt_nonneg (U 0)).eq_or_lt with he|ht
  · change Real.sqrt (U 0) ≤ _
    rw [← he]
    exact integral_nonneg (fun _ => Real.sqrt_nonneg _)
  apply le_of_mul_le_mul_left _ ht
  rw [← sq, Real.sq_sqrt (show 0 ≤ U 0 from integral_nonneg fun _ => sq_nonneg _)]
  exact hA

#print axioms sqrt_average
end Helson

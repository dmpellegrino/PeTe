import AngularMultiplier
noncomputable section
namespace Helson
open MeasureTheory Set Real
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem escape_layer {F : X → ℝ} (mf : Measurable F) (hi : Integrable F μ) (T : ℝ) :
    IntegrableOn (fun t => μ.real {x | t < F x}) (Ici T) ∧
    (∫ t in Ici T, μ.real {x | t < F x}) = ∫ x, max (F x-T) 0 ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ici T)
  let f := fun x (t : ℝ) => if t < F x then (1:ℝ) else 0
  have hm : Measurable f.uncurry := by
    unfold Function.uncurry f
    exact Measurable.ite (measurableSet_lt measurable_snd (mf.comp measurable_fst))
      measurable_const measurable_const
  have eq (x) : (∫ t, f x t ∂ν) = max (F x-T) 0 := by
    have e : f x = (Iio (F x)).indicator (1 : ℝ → ℝ) := by
      funext t
      simp [f,indicator]
    rw [e,integral_indicator_one measurableSet_Iio]
    change (ν (Iio (F x))).toReal = _
    unfold ν
    rw [Measure.restrict_apply measurableSet_Iio,inter_comm]
    exact volume_real_Ico
  have hf : Integrable f.uncurry (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      have e : f x = (Iio (F x)).indicator (1 : ℝ → ℝ) := by
        funext t
        simp [f,indicator]
      change Integrable (f x) ν
      rw [e,integrable_indicator_iff measurableSet_Iio]
      apply integrableOn_const.mpr
      right
      unfold ν
      rw [Measure.restrict_apply measurableSet_Iio,inter_comm]
      exact (show (volume : Measure ℝ) (Ico T (F x)) < ⊤ from measure_Ico_lt_top)
    have h := (hi.sub (integrable_const T)).sup (integrable_const (0:ℝ))
    apply h.congr
    filter_upwards with x
    change max (F x-T) 0 = ∫ t, ‖f x t‖ ∂ν
    rw [← eq x]
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : t < F x <;> simp [f,h]
  have eg : (fun t => ∫ x, f x t ∂μ) = fun t => μ.real {x | t < F x} := by
    funext t
    have h : (fun x => f x t) = {x | t < F x}.indicator (1 : X → ℝ) := by
      funext x
      simp [f,indicator]
    rw [h,integral_indicator_one (measurableSet_lt measurable_const mf)]
  rw [← eg]
  refine ⟨hf.integral_prod_right,?_⟩
  change (∫ t, ∫ x, f x t ∂μ ∂ν) = _
  rw [← integral_integral_swap (f := f) hf]
  simp_rw [eq]

theorem rejected_integral {W : X → ℝ} (mw : Measurable W) (iw : Integrable W μ)
    {A H C b : ℝ} (ha : 0 ≤ A) (hw : ∀ x, A/2 ≤ W x) (hc : 0 ≤ C)
    (hb : 0 ≤ b) (hu : b ≤ 2) (S : ℝ → Set X) (hs : Antitone S)
    (he : ∀ t ≥ H+A, S t ⊆ {x | t < H+C+b*W x}) :
    IntegrableOn (fun t => μ.real (S t)) (Ici (H+A)) ∧
    (∫ t in Ici (H+A), μ.real (S t)) ≤ C+b*((∫ x, W x ∂μ)-A/2) := by
  let F := fun x => H+C+b*W x
  have mf : Measurable F := measurable_const.add (measurable_const.mul mw)
  have hi : Integrable F μ := (integrable_const _).add (iw.const_mul _)
  obtain ⟨ht,et⟩ := escape_layer mf hi (H+A)
  have ms : Antitone (fun t => μ.real (S t)) := fun _ _ h => measureReal_mono (hs h)
  have hle : ∀ᵐ t ∂volume.restrict (Ici (H+A)), μ.real (S t) ≤ μ.real {x | t < F x} := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t h
    exact measureReal_mono (he t h)
  have is' : IntegrableOn (fun t => μ.real (S t)) (Ici (H+A)) := by
    apply ht.mono' ms.measurable.aestronglyMeasurable
    filter_upwards [hle] with t h
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  refine ⟨is',(integral_mono_ae is' ht hle).trans ?_⟩
  rw [et]
  have hd : Integrable (fun x => W x-A/2) μ := iw.sub (integrable_const (A/2))
  have e : (∫ x, C+b*(W x-A/2) ∂μ) = C+b*((∫ x, W x ∂μ)-A/2) := by
    rw [integral_add (integrable_const _) (hd.const_mul _),integral_const_mul,
      integral_sub iw (integrable_const _)]
    simp
  rw [← e]
  apply integral_mono ((hi.sub (integrable_const _)).sup (integrable_const _))
    ((integrable_const _).add (hd.const_mul _))
  intro x
  change max (H+C+b*W x-(H+A)) 0 ≤ C+b*(W x-A/2)
  exact max_le (by nlinarith) (add_nonneg hc (mul_nonneg hb (sub_nonneg.mpr (hw x))))

#print axioms escape_layer
#print axioms rejected_integral
end Helson

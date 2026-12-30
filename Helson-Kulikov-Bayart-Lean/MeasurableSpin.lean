import RawPhase
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p s : ℝ} {B : (Fin n → ℂ) → ℂ}

def rawSlice (B : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) (x : Phase n) := B (phaseSpin x y)

def sliceForm (d : Mode n → ℝ) (B : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :=
  ∑' k : Mode n, d k * ‖mFourierCoeff (rawSlice B y) k‖^2

theorem raw_norm (hp : 1 < p) (mb : Measurable B)
    (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p)) :
    let N := fun y => ∫ x : Phase n, ‖B (phaseSpin x y)‖^2
    (∀ᵐ y ∂bergmanLaw n p, MemLp (rawSlice B y) 2 volume) ∧
    Integrable N (bergmanLaw n p) ∧
    (∫ y, N y ∂bergmanLaw n p) = ∫ y, ‖B y‖^2 ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let f := fun y => ‖B y‖^2
  let G := fun (x : Phase n) y => f (phaseSpin x y)
  have hi := ib
  have he (x : Phase n) : (∫ y, G x y ∂μ) = ∫ y, f y ∂μ := by
    have h := integral_map (phase_bergman hp x).measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (phaseSpin x) μ) from
        (mb.norm.pow_const 2).aestronglyMeasurable)
    rw [(phase_bergman hp x).map_eq] at h
    exact h.symm
  have hG : Integrable G.uncurry (volume.prod μ) := by
    have cg : Measurable G.uncurry := (mb.norm.pow_const 2).comp phase_cont.measurable
    apply (integrable_prod_iff cg.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun x =>
      ((phase_bergman hp x).integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
    change Integrable (fun x => ∫ y, ‖G x y‖ ∂μ) volume
    have hn (x y) : ‖G x y‖ = G x y := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [hn,he]
    exact integrable_const _
  have h := integral_integral_swap (f := G) hG
  simp_rw [he] at h
  refine ⟨?_,hG.integral_prod_right,?_⟩
  · filter_upwards [((integrable_prod_iff' hG.aestronglyMeasurable).mp hG).1] with y hy
    have ms : Measurable (rawSlice B y) := mb.comp (phase_cont.measurable.comp
      (measurable_id.prodMk measurable_const))
    exact (memLp_two_iff_integrable_sq_norm ms.aestronglyMeasurable).mpr hy
  simpa [Measure.real] using h.symm

theorem raw_spin_average (hp : 1 < p) (hs : 0 < s) (mb : Measurable B)
    (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p)) :
    let μ := paired (bergmanLaw n p) s
    let F := fun z : PairSpace n => ∫ x, ‖rawSlice B z.1 x - rawSlice B z.1 (x+angleVector z.2)‖^2
    Integrable F μ ∧ (∫ z, F z ∂μ) = ∫ z, spinDiff B z ∂μ := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  let μ := paired (bergmanLaw n p) s
  letI : IsProbabilityMeasure μ := by unfold μ paired; infer_instance
  let ν := (volume : Measure (Phase n))
  let T := fun x : Phase n => Prod.map (phaseSpin x) (id : (Fin n → ℝ) → _)
  have ht (x) : MeasurePreserving (T x) μ μ :=
    (phase_bergman hp x).prod (MeasurePreserving.id (angleLaw n s))
  let G := fun x z => spinDiff B (T x z)
  have ib := spin_integrable_sq hp hs mb ib
  have cg : Measurable G.uncurry := by
    have c : Continuous (fun a : Phase n × PairSpace n => phaseSpin a.1 a.2.1) :=
      phase_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have ct : Continuous (fun a : Phase n × PairSpace n => spin a.2.2 (phaseSpin a.1 a.2.1)) := by
      apply continuous_pi
      intro j
      exact (show Continuous (fun a : Phase n × PairSpace n =>
        Complex.exp (a.2.2 j * Complex.I)) by fun_prop).mul ((continuous_apply j).comp c)
    exact ((mb.comp c.measurable).sub (mb.comp ct.measurable)).norm.pow_const 2
  have hi (x) : Integrable (G x) μ := ((ht x).integrable_comp ib.aestronglyMeasurable).mpr ib
  have he (x) : (∫ z, G x z ∂μ) = ∫ z, spinDiff B z ∂μ := by
    have h := integral_map (ht x).measurable.aemeasurable
      (show AEStronglyMeasurable (spinDiff B) (Measure.map (T x) μ) by
        rw [(ht x).map_eq]; exact ib.aestronglyMeasurable)
    rw [(ht x).map_eq] at h
    exact h.symm
  have ig : Integrable G.uncurry (ν.prod μ) := by
    apply (integrable_prod_iff cg.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall hi,?_⟩
    change Integrable (fun x => ∫ z, ‖G x z‖ ∂μ) ν
    have e (x z) : ‖G x z‖ = G x z := Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [e,he]
    exact integrable_const _
  have eq (z : PairSpace n) (x : Phase n) :
      ‖rawSlice B z.1 x - rawSlice B z.1 (x+angleVector z.2)‖^2 = G x z := by
    simp only [rawSlice,phase_shift]
    rfl
  dsimp only
  simp_rw [eq]
  refine ⟨ig.integral_prod_right,?_⟩
  have h := integral_integral_swap (f := G) ig
  simp_rw [he] at h
  simpa [ν,Measure.real] using h.symm

theorem raw_spectrum (hp : 1 < p) (hs : 0 < s) (mb : Measurable B)
    (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p)) :
    let E := fun y => sliceForm (jointDamping s) B y
    Integrable E (bergmanLaw n p) ∧ spinEnergy p s B = ∫ y, E y ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  let E := fun y => sliceForm (jointDamping s) B y
  obtain ⟨hi,he⟩ := raw_spin_average hp hs mb ib
  unfold paired at hi he
  have ht := hi.integral_prod_left
  rw [integral_prod _ hi] at he
  change Integrable (fun y => ∫ t, rawDiff (rawSlice B y) t ∂angleLaw n s) (bergmanLaw n p) at ht
  change (∫ y, ∫ t, rawDiff (rawSlice B y) t ∂angleLaw n s ∂bergmanLaw n p) = _ at he
  have ha : (fun y => ∫ t, rawDiff (rawSlice B y) t ∂angleLaw n s) =ᵐ[bergmanLaw n p]
      (fun y => 2 * sliceForm (jointDamping s) B y) := by
    filter_upwards [(raw_norm hp mb ib).1] with y hy
    simp only [raw_energy hs hy,torusEnergy,phase_coeff hy,sliceForm]
  rw [integral_congr_ae ha] at he
  have ht := ht.congr ha
  refine ⟨?_,?_⟩
  · simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using ht.div_const 2
  · rw [spinEnergy,paired,← he,integral_const_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

#print axioms raw_spectrum
end Helson

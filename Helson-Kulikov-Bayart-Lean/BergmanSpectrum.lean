import PhaseEnergy
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p s : ℝ} {B : (Fin n → ℂ) → ℂ}

def phaseSpin (x : Phase n) (y : Fin n → ℂ) (j : Fin n) := fourier 1 (x j) * y j

theorem phase_cont : Continuous (Function.uncurry (phaseSpin (n := n))) := by
  apply continuous_pi
  intro j
  exact ((fourier 1).continuous.comp ((continuous_apply j).comp continuous_fst)).mul
    ((continuous_apply j).comp continuous_snd)

theorem phase_bergman (hp : 1 < p) (x : Phase n) :
    MeasurePreserving (phaseSpin x) (bergmanLaw n p) (bergmanLaw n p) := by
  let t := fun j => (fourier 1 (x j)).arg
  have h : phaseSpin x = spin t := by
    funext y j
    have he := Complex.norm_mul_exp_arg_mul_I (fourier 1 (x j))
    have hn : ‖fourier 1 (x j)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    rw [hn,Complex.ofReal_one,one_mul] at he
    unfold phaseSpin spin t
    rw [he]
  rw [h]
  exact spin_bergman hp t

theorem phase_shift (x : Phase n) (t : Fin n → ℝ) (y : Fin n → ℂ) :
    phaseSpin (x+angleVector t) y = spin t (phaseSpin x y) := by
  funext j
  have he : fourier 1 (x j+anglePoint (t j)) = fourier 1 (x j)*fourier 1 (anglePoint (t j)) := by
    simp only [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  simp only [phaseSpin,Pi.add_apply,angleVector,he,angle_char,Int.cast_one,one_mul,spin]
  ring

def phaseSlice (cb : Continuous B) (y : Fin n → ℂ) : C(Phase n,ℂ) :=
  ⟨fun x => B (phaseSpin x y),cb.comp (phase_cont.comp (continuous_id.prodMk continuous_const))⟩

theorem phase_spin_average (hp : 1 < p) (hs : 0 < s) (cb : Continuous B) :
    let μ := paired (bergmanLaw n p) s
    let F := fun z : PairSpace n => ∫ x, ‖phaseSlice cb z.1 x - phaseSlice cb z.1 (x+angleVector z.2)‖^2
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
  have ib := spin_integrable_sq hp hs cb.measurable (joint_cont_integrable hp (cb.norm.pow 2))
  have cg : Continuous G.uncurry := by
    have c : Continuous (fun a : Phase n × PairSpace n => phaseSpin a.1 a.2.1) :=
      phase_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have ct : Continuous (fun a : Phase n × PairSpace n => spin a.2.2 (phaseSpin a.1 a.2.1)) := by
      apply continuous_pi
      intro j
      exact (show Continuous (fun a : Phase n × PairSpace n =>
        Complex.exp (a.2.2 j * Complex.I)) by fun_prop).mul ((continuous_apply j).comp c)
    exact ((cb.comp c).sub (cb.comp ct)).norm.pow 2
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
      ‖phaseSlice cb z.1 x - phaseSlice cb z.1 (x+angleVector z.2)‖^2 = G x z := by
    simp only [phaseSlice,ContinuousMap.coe_mk,phase_shift]
    rfl
  dsimp only
  simp_rw [eq]
  refine ⟨ig.integral_prod_right,?_⟩
  have h := integral_integral_swap (f := G) ig
  simp_rw [he] at h
  simpa [ν,Measure.real] using h.symm

#print axioms phase_spin_average
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus MvPolynomial
open scoped Topology
variable {n : ℕ} {p s κ : ℝ} {B : (Fin n → ℂ) → ℂ}

theorem mazur_continuous (hk : 1 < κ) : Continuous (mazur κ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    have hc : Continuous (fun x : ℂ => ‖x‖^(κ/2)) :=
      continuous_norm.rpow_const fun _ => Or.inr (by linarith)
    have he : (fun x : ℂ => ‖mazur κ x‖) = fun x => ‖x‖^(κ/2) := by
      funext x
      rw [mazur_norm,mazur_size hk (norm_nonneg _)]
    rw [ContinuousAt,show mazur κ 0 = 0 by simp [mazur],tendsto_zero_iff_norm_tendsto_zero,he]
    simpa [ContinuousAt,Real.zero_rpow (by linarith : κ/2 ≠ 0)] using hc.continuousAt (x := 0)
  · unfold mazur mazurFactor
    exact (Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr h)))).mul continuousAt_id

theorem spin_spectrum (hp : 1 < p) (hs : 0 < s) (cb : Continuous B) :
    let E := fun y => torusEnergy s (torusLp (phaseSlice cb y))
    Integrable E (bergmanLaw n p) ∧ spinEnergy p s B = ∫ y, E y ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  let E := fun y => torusEnergy s (torusLp (phaseSlice cb y))
  obtain ⟨hi,he⟩ := phase_spin_average hp hs cb
  unfold paired at hi he
  have ht := hi.integral_prod_left
  rw [integral_prod _ hi] at he
  change Integrable (fun y => ∫ t, phaseDiff (phaseSlice cb y) t ∂angleLaw n s) (bergmanLaw n p) at ht
  change (∫ y, ∫ t, phaseDiff (phaseSlice cb y) t ∂angleLaw n s ∂bergmanLaw n p) = _ at he
  simp_rw [phase_energy hs] at ht he
  refine ⟨?_,?_⟩
  · simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using ht.div_const 2
  · rw [spinEnergy,paired,← he,integral_const_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem mazur_spectrum (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (t : ℝ) :
    let cb : Continuous (mazurPoly κ P) := (mazur_continuous hk).comp P.continuous_eval
    energyTime p (mazurPoly κ P) t =
      ∫ y, torusEnergy (exp (-t)) (torusLp (phaseSlice cb y)) ∂bergmanLaw n p :=
  (spin_spectrum hp (exp_pos (-t)) (B := mazurPoly κ P)
    ((mazur_continuous hk).comp P.continuous_eval)).2

#print axioms spin_spectrum
#print axioms mazur_spectrum
end Helson

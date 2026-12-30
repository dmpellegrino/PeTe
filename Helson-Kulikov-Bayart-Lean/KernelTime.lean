import BoundedKernels
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p s : ℝ}

theorem one_gap_formula (hp : 1 < p) (B : OneDisk p) (θ : ℝ) :
    oneGap B θ = ∫ z, ‖B z - B (turn θ z)‖^2 ∂bergman p := by
  letI := bergman_probability hp
  rw [oneGap,lp_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub B (oneTurn p θ B),
    Lp.coeFn_compMeasurePreserving B (turn_bergman p θ)] with z h k
  change oneTurn p θ B z = B (turn θ z) at k
  rw [h,Pi.sub_apply,k]

namespace ClockData
variable (a : ClockData n p)

def kernelAt (i : Fin (n+1)) (t : ℝ) : OneDisk p :=
  if a.onset i ≤ t then a.B i else cutMap (a.inner_meas t) (a.B i)

def kernelValue (i : Fin (n+1)) (t : ℝ) (z : ℂ) :=
  if a.onset i ≤ t ∨ a.depth z ≤ t then a.B i z else 0

theorem kernel_ae (i : Fin (n+1)) (t : ℝ) :
    ⇑(a.kernelAt i t) =ᵐ[bergman p] a.kernelValue i t := by
  filter_upwards [mask_ae (a.inner_meas t) (a.B i)] with z hz
  by_cases h : a.onset i ≤ t
  · simp [kernelAt,kernelValue,h]
  · simp only [kernelAt,h,if_false,hz]
    simp [kernelValue,indicator,innerSet,h]

theorem kernel_meas (hp : 1 < p) (i : Fin (n+1)) : Measurable (a.kernelEnergy i) := by
  letI := bergman_probability hp
  have mv : Measurable (a.kernelValue i).uncurry :=
    Measurable.ite ((measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le (a.depth_meas.comp measurable_snd) measurable_fst))
      ((Lp.stronglyMeasurable (a.B i)).measurable.comp measurable_snd) measurable_const
  let F := fun (x : ℝ × ℝ) (z : ℂ) =>
    ‖a.kernelValue i x.1 z - a.kernelValue i x.1 (turn x.2 z)‖^2
  have mf : Measurable F.uncurry := by
    have mt : Measurable (fun x : (ℝ × ℝ) × ℂ => turn x.1.2 x.2) := by unfold turn; fun_prop
    exact ((mv.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
      (mv.comp ((measurable_fst.comp measurable_fst).prodMk mt))).norm.pow_const 2
  have me : (fun x : ℝ × ℝ => oneGap (a.kernelAt i x.1) x.2) =
      fun x => ∫ z, F x z ∂bergman p := by
    funext x
    rw [one_gap_formula hp]
    apply integral_congr_ae
    filter_upwards [a.kernel_ae i x.1,
      (turn_bergman p x.2).quasiMeasurePreserving.ae (a.kernel_ae i x.1)] with z h k
    unfold F
    rw [h,k]
  have mg : Measurable (fun x : ℝ × ℝ => oneGap (a.kernelAt i x.1) x.2) := by
    rw [me]
    exact mf.stronglyMeasurable.integral_prod_right.measurable
  change Measurable fun t => (∫ θ, oneGap (a.kernelAt i t) θ ∂angleMeasure (exp (-t)))/2
  simp_rw [angle_formula (exp_pos _)]
  have md : Measurable (fun x : ℝ × ℝ => poissonDensity (exp (-x.1)) x.2) := by
    unfold poissonDensity
    fun_prop
  exact ((mg.mul md).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc (-π) π))).measurable.div_const _

theorem kernel_mono (hp : 1 < p) (i : Fin (n+1)) (t : ℝ) :
    a.kernelEnergy i t ≤ oneEnergy (exp (-t)) (a.B i) := by
  unfold kernelEnergy
  split
  · exact le_rfl
  · exact energy_cut hp (exp_pos _) (a.inner_meas t)
      (fun θ z => by simp [innerSet,depth,radialDepth,turn_norm]) _

theorem kernel_integrable (hp : 1 < p) (i : Fin (n+1))
    (hb : IntegrableOn (fun t => oneEnergy (exp (-t)) (a.B i)) (Ici a.start)) :
    IntegrableOn (a.kernelEnergy i) (Ici a.start) := by
  apply Integrable.mono' hb (a.kernel_meas hp i).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ a.kernelEnergy i t from one_nonneg _ _)]
  exact a.kernel_mono hp i t

#print axioms kernel_integrable
end ClockData
end Helson

namespace Helson
open MeasureTheory Real Set
variable {p s : ℝ}

theorem angle_cos_moment (hs : 0 < s) :
    Integrable (fun t => 1 - Real.cos t) (angleMeasure s) ∧
    (∫ t, 1 - Real.cos t ∂angleMeasure s) = 1 - Real.exp (-s) := by
  letI := angle_probability hs
  have hi : Integrable (fun t : ℝ => Complex.exp (t * Complex.I)) (angleMeasure s) := by
    apply (integrable_const (1:ℝ)).mono' ((show Continuous (fun t : ℝ => Complex.exp (t * Complex.I)) by fun_prop).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I t).le
  have hr := integral_re hi
  have he := poisson_reproduce hs (fun z => z) (by apply DifferentiableOn.diffContOnCl; fun_prop)
  rw [he] at hr
  change (∫ t : ℝ, (Complex.exp (t * Complex.I)).re ∂angleMeasure s) = Real.exp (-s) at hr
  have hcos : (fun t : ℝ => (Complex.exp (t * Complex.I)).re) = Real.cos := by
    funext t
    simp [Complex.exp_re] <;> ring
  have hc : Integrable Real.cos (angleMeasure s) := by rw [← hcos]; exact hi.re
  refine ⟨(integrable_const _).sub hc,?_⟩
  rw [integral_sub (integrable_const _) hc,← hcos,hr]
  simp

theorem angular_energy_bound (hp : 1 < p) (hs : 0 < s) (B : OneDisk p)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ θ, oneGap B θ ≤ 2*C*(1-Real.cos θ)) :
    oneEnergy s B ≤ C*s := by
  obtain ⟨hi,he⟩ := angle_cos_moment hs
  have h := integral_mono (gap_integrable hp hs B) (hi.const_mul (2*C)) hb
  rw [integral_const_mul,he] at h
  have k := mul_le_mul_of_nonneg_left (show 1-exp (-s) ≤ s by linarith [add_one_le_exp (-s)]) hc
  unfold oneEnergy
  linarith

theorem one_time_meas (hp : 1 < p) (B : OneDisk p) :
    Measurable (fun t => oneEnergy (exp (-t)) B) := by
  letI := bergman_probability hp
  have mb := (Lp.stronglyMeasurable B).measurable
  have mt : Measurable (fun x : ℝ × ℂ => turn x.1 x.2) := by unfold turn; fun_prop
  have mg : Measurable (oneGap B) := by
    rw [funext (one_gap_formula hp B)]
    exact (((mb.comp measurable_snd).sub (mb.comp mt)).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have md : Measurable (fun x : ℝ × ℝ => poissonDensity (exp (-x.1)) x.2) := by
    unfold poissonDensity
    fun_prop
  unfold oneEnergy
  simp_rw [angle_formula (exp_pos _)]
  exact (((mg.comp measurable_snd).mul md).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Icc (-π) π))).measurable.div_const _

theorem one_time_integrated (hp : 1 < p) (B : OneDisk p) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ θ, oneGap B θ ≤ 2*C*(1-Real.cos θ)) (T : ℝ) :
    IntegrableOn (fun t => oneEnergy (exp (-t)) B) (Ici T) ∧
    (∫ t in Ici T, oneEnergy (exp (-t)) B) ≤ C*exp (-T) := by
  unfold IntegrableOn
  rw [← restrict_Ioi_eq_restrict_Ici]
  have hm := (integrableOn_exp_neg_Ioi T).const_mul C
  have hi : IntegrableOn (fun t => oneEnergy (exp (-t)) B) (Ioi T) := by
    apply Integrable.mono' hm (one_time_meas hp B).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (one_nonneg _ _)]
    exact angular_energy_bound hp (exp_pos _) B hc hb
  refine ⟨hi,?_⟩
  rw [← integral_exp_neg_Ioi T,← integral_const_mul]
  exact integral_mono hi hm (fun _ => angular_energy_bound hp (exp_pos _) B hc hb)

#print axioms one_time_integrated
end Helson

namespace Helson
open MeasureTheory Real Set
variable {p : ℝ}

theorem gap_of_lipschitz (hp : 1 < p) (B : OneDisk p)
    {f : ℂ → ℂ} (hf : ⇑B =ᵐ[bergman p] f)
    {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → ‖f z-f w‖ ≤ L*‖z-w‖) (θ : ℝ) :
    oneGap B θ ≤ 2*L^2*(1-Real.cos θ) := by
  letI := bergman_probability hp
  have hc : ‖1-Complex.exp (θ*Complex.I)‖^2 = 2*(1-Real.cos θ) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,one_mul,Complex.conj_re,
      Complex.normSq_eq_norm_sq,Complex.norm_exp_ofReal_mul_I]
    simp [Complex.exp_re] <;> ring
  rw [one_gap_formula hp]
  have hn : ∀ᵐ z ∂bergman p, 0 ≤ ‖B z - B (turn θ z)‖^2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  refine (integral_mono_of_nonneg hn (integrable_const (2*L^2*(1-Real.cos θ))) ?_).trans_eq (by simp)
  filter_upwards [hf,(turn_bergman p θ).quasiMeasurePreserving.ae hf,disk_ae p] with z he hk hz
  rw [he,hk]
  have hb := h z (turn θ z) hz (by rwa [turn_norm])
  have ht : z-turn θ z = (1-Complex.exp (θ*Complex.I))*z := by rw [turn,sub_mul,one_mul]
  rw [ht,norm_mul] at hb
  have hm := hb.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hz) hl)
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans_eq ?_
  rw [mul_pow,hc]
  ring

#print axioms gap_of_lipschitz
end Helson

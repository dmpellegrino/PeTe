import Endpoint63
noncomputable section
namespace Helson
open MeasureTheory Set

def dir64 (z : ℂ) := if z = 0 then 1 else (‖z‖:ℂ)⁻¹*z

theorem norm_dir64 (z : ℂ) : ‖dir64 z‖ = 1 := by
  unfold dir64
  split
  · exact norm_one
  next hz =>
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem dir_meas64 : Measurable dir64 := by
  unfold dir64
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem dir_turn64 (p : ℝ) (u : ℂ) :
    MeasurePreserving (fun z => dir64 u * z) (bergman p) (bergman p) := by
  have he := Complex.norm_mul_exp_arg_mul_I (dir64 u)
  rw [norm_dir64,Complex.ofReal_one,one_mul] at he
  have e : turn (dir64 u).arg = (fun z => dir64 u * z) := by
    funext z
    rw [turn,he]
  rw [← e]
  exact turn_bergman _ _

theorem dir_mean64 (p : ℝ) (u : ℂ) (f : ℂ → ℝ) (mf : Measurable f) :
    (∫ z, f (dir64 u * dir64 z) ∂bergman p) = ∫ z, f (dir64 z) ∂bergman p := by
  have ht := dir_turn64 p u
  have h := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => f (dir64 z))
      (Measure.map (fun z => dir64 u * z) (bergman p)) from
      (mf.comp dir_meas64).aestronglyMeasurable)
  rw [ht.map_eq] at h
  refine (integral_congr_ae ?_).trans h.symm
  have hn : ∀ᵐ z ∂bergman p, z ≠ 0 := by
    unfold bergman
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    apply ae_restrict_of_ae
    simp [ae_iff]
  filter_upwards [hn] with z hz
  have hu := norm_ne_zero_iff.mp (show ‖dir64 u‖ ≠ 0 by rw [norm_dir64]; norm_num)
  have he : dir64 (dir64 u*z) = dir64 u * dir64 z := by
    have e (t : ℂ) (ht : t ≠ 0) : dir64 t = (‖t‖:ℂ)⁻¹*t := if_neg ht
    rw [e _ (mul_ne_zero hu hz),norm_mul,norm_dir64,one_mul,e z hz,mul_left_comm]
  rw [he]

theorem direction64 {p : ℝ} (hp : 1 < p) :
    MeasurePreserving dir64 (bergman p) (Measure.map dir64 (bergman 2)) := by
  letI := bergman_probability hp
  letI := bergman_probability (show (1:ℝ) < 2 by norm_num)
  refine ⟨dir_meas64,?_⟩
  ext s hs
  rw [Measure.map_apply dir_meas64 hs,Measure.map_apply dir_meas64 hs]
  let f := s.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator hs
  let F := fun z u => f (dir64 u * dir64 z)
  have hi : Integrable (Function.uncurry F) ((bergman p).prod (bergman 2)) := by
    have hm : Measurable (Function.uncurry F) := mf.comp
      ((dir_meas64.comp measurable_snd).mul (dir_meas64.comp measurable_fst))
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    simp only [Function.uncurry,F,f,indicator]
    split <;> simp
  have h := integral_integral_swap (f := F) hi
  have he (z) : (∫ u, F z u ∂bergman 2) = ∫ u, f (dir64 u) ∂bergman 2 := by
    unfold F
    simp_rw [fun u => mul_comm (dir64 u) (dir64 z)]
    exact dir_mean64 2 z f mf
  have he' (u) : (∫ z, F z u ∂bergman p) = ∫ z, f (dir64 z) ∂bergman p :=
    dir_mean64 p u f mf
  simp_rw [he,he'] at h
  have hf : (fun z => f (dir64 z)) = (dir64 ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
    funext z
    by_cases hz : dir64 z ∈ s <;> simp [f,hz]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [show (∫ z, f (dir64 z) ∂bergman 2) = ∫ z, (dir64 ⁻¹' s).indicator (fun _ => (1:ℝ)) z ∂bergman 2 from integral_congr_ae (Filter.Eventually.of_forall (congrFun hf)),
      show (∫ z, f (dir64 z) ∂bergman p) = ∫ z, (dir64 ⁻¹' s).indicator (fun _ => (1:ℝ)) z ∂bergman p from integral_congr_ae (Filter.Eventually.of_forall (congrFun hf)),
      integral_indicator (dir_meas64 hs),integral_indicator (dir_meas64 hs),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h.symm

#print axioms direction64
end Helson

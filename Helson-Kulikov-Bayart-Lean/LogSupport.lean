import StrongSupport
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p : ℝ}

theorem log_support_mean (hp : 1 < p) (H : ℂ → ℂ)
    (dh : DifferentiableOn ℂ H (Metric.closedBall 0 1)) :
    Integrable (fun z => (H z).re * log (diskV p z)) (bergman p) ∧
    (∫ z, (H z).re * log (diskV p z) ∂bergman p) = (H 0).re * (-(p/(p-1))) := by
  letI := bergman_probability hp
  let F := fun z => log (diskV p z)
  let G := fun z => H (diskClip z)
  have cg : Continuous G := dh.continuousOn.comp_continuous clip_cont (by
    intro z; rw [Metric.mem_closedBall,dist_zero_right]; exact clip_norm _)
  have mf : Measurable F := by unfold F diskV; fun_prop
  have hf (t z) : F (turn t z) = F z := by simp [F,diskV,turn_norm]
  have iF : Integrable F (bergman p) := disk_log_integrable hp
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2*π))
  letI : IsFiniteMeasure μ := by unfold μ; infer_instance
  let f := fun z => (F z : ℂ) * G z
  have m : Measurable f := (Complex.continuous_ofReal.measurable.comp mf).mul cg.measurable
  obtain ⟨M,hM⟩ := disk_bdd hp cg.norm
  have hi : Integrable f (bergman p) := by
    apply (iF.norm.mul_const M).mono' m.aestronglyMeasurable
    filter_upwards [hM] with z hz
    unfold f; rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  let U := fun x : ℝ × ℂ => turn x.1 x.2
  have cu : Continuous U := by unfold U turn; fun_prop
  have mj := (m.comp cu.measurable).aestronglyMeasurable (μ := μ.prod (bergman p))
  have hj : Integrable (f ∘ U) (μ.prod (bergman p)) := by
    apply (integrable_prod_iff mj).mpr
    constructor
    · filter_upwards with t
      exact ((turn_bergman p t).integrable_comp hi.aestronglyMeasurable).mpr hi
    · have he (t : ℝ) : (∫ z, ‖f (turn t z)‖ ∂(bergman p)) = ∫ z, ‖f z‖ ∂(bergman p) := by
        have e := integral_map (turn_bergman p t).measurable.aemeasurable
          (show AEStronglyMeasurable (fun z => ‖f z‖) (Measure.map (turn t) (bergman p)) by
            rw [(turn_bergman p t).map_eq]
            exact hi.norm.aestronglyMeasurable)
        rw [(turn_bergman p t).map_eq] at e
        exact e.symm
      change Integrable (fun t => ∫ z, ‖f (turn t z)‖ ∂(bergman p)) μ
      simp_rw [he]
      exact integrable_const _
  have ht (t : ℝ) : (∫ z, f (turn t z) ∂(bergman p)) = ∫ z, f z ∂(bergman p) := by
    have e := integral_map (turn_bergman p t).measurable.aemeasurable
      (show AEStronglyMeasurable f (Measure.map (turn t) (bergman p)) by
        rw [(turn_bergman p t).map_eq]
        exact hi.aestronglyMeasurable)
    rw [(turn_bergman p t).map_eq] at e
    exact e.symm
  have hh := integral_integral_swap (f := fun t z => f (turn t z)) hj
  simp_rw [ht] at hh
  have he : (∫ z, (∫ t, f (turn t z) ∂μ) ∂bergman p) = (2*π:ℂ) * ((∫ z, (F z : ℂ) ∂bergman p) * H 0) := by
    rw [← integral_mul_const,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [disk_ae p] with z hz
    have hg (t) : G (turn t z) = H (turn t z) := by
      unfold G; rw [clip_eq (by rwa [turn_norm])]
    unfold f μ
    simp_rw [hf,hg,integral_const_mul,turn_mean H dh hz]
    ring
  rw [he] at hh
  unfold μ at hh
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,intervalIntegral.integral_const,
    sub_zero,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
  have heq := mul_left_cancel₀ (by exact_mod_cast two_pi_pos.ne' : (2:ℂ)*π ≠ 0) hh
  have h := integral_re hi
  rw [heq,integral_complex_ofReal] at h
  unfold F at h
  rw [disk_log_value hp] at h
  have eq : (fun z => (H z).re * log (diskV p z)) =ᵐ[bergman p] (fun z => (f z).re) := by
    filter_upwards [disk_ae p] with z hz
    simp [f,G,F,clip_eq hz,Complex.mul_re,mul_comm]
  refine ⟨hi.re.congr eq.symm,?_⟩
  rw [integral_congr_ae eq]
  refine h.trans ?_
  change (((-(p/(p-1)):ℝ):ℂ) * H 0).re = _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm]

#print axioms log_support_mean
end Helson

import FarmerJohnson.IntegralTraceIBP

/-! Specialization of weighted trace integration to compact radial shells. -/
open scoped BigOperators RealInnerProductSpace
open MeasureTheory Set
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ}

def shellCutoff (a : ℝ) (x : L2Vec d) : ℝ := radialCutoff a (‖x‖^2)
def shellWeight (a : ℝ) (x : L2Vec d) : ℝ := radialWeight a (‖x‖^2)

theorem shellCutoff_contDiff (a : ℝ) :
    ContDiff ℝ 1 (shellCutoff a : L2Vec d → ℝ) :=
  (radialCutoff_contDiff a).comp (contDiff_norm_sq ℝ)

theorem shellWeight_continuous (a : ℝ) :
    Continuous (shellWeight a : L2Vec d → ℝ) :=
  (radialWeight_continuous a).comp (continuous_norm.pow 2)

theorem shellCutoff_grad (a : ℝ) (x : L2Vec d) (i : Fin d) :
    fderiv ℝ (shellCutoff a) x (EuclideanSpace.single i 1) = -shellWeight a x * x i := by
  have h := (radialCutoff_hasDerivAt a (‖x‖^2)).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [show fderiv ℝ (shellCutoff a) x = _ from h.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul, innerSL_apply,
    EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]
  unfold shellWeight
  ring

theorem shellCutoff_compact (a : ℝ) (ha : a ≤ 1) :
    HasCompactSupport (shellCutoff a : L2Vec d → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:L2Vec d) 1)
  intro x hx
  by_contra h
  have hh : 1 < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using h
  exact hx (radialCutoff_zero_outer a _ ha (by nlinarith))

theorem shellWeight_compact (a : ℝ) (ha : a ≤ 1) :
    HasCompactSupport (shellWeight a : L2Vec d → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:L2Vec d) 1)
  intro x hx
  by_contra h
  have hh : 1 < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using h
  exact hx (radialWeight_zero_outer a _ ha (by nlinarith))

variable (μ : Measure (L2Vec d)) [Measure.IsAddHaarMeasure μ]

theorem shellCutoff_integral_pos (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) :
    0 < ∫ x, shellCutoff a x ∂μ := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0:L2Vec d)) (shellCutoff_contDiff a).continuous (shellCutoff_compact a ha'.le)
    (fun x => radialCutoff_nonneg _ _ ha'.le)
  unfold shellCutoff
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [radialCutoff_inner a 0 ha'.le ha]
  have hpos : 0 < (1-a)^2/2 := by
    have : 0 < 1-a := by linarith
    positivity
  exact ne_of_gt hpos

theorem shellTrace_eq (Φ : L2Vec d → L2Vec d) (a : ℝ) (ha : a ≤ 1)
    (hΦ : ContDiff ℝ 1 Φ) :
    (∫ x, shellCutoff a x * traceField Φ x ∂μ) =
      ∫ x, shellWeight a x * ⟪Φ x,x⟫ ∂μ :=
  weighted_trace_identity μ Φ (shellCutoff a) (shellWeight a)
    hΦ (shellCutoff_contDiff a) (shellCutoff_compact a ha) (shellCutoff_grad a)

theorem shellMoment_eq (a : ℝ) (ha : a ≤ 1) :
    (∫ x, shellWeight a x * ‖x‖^2 ∂μ) =
      (d:ℝ) * (∫ x, shellCutoff a x ∂μ) := by
  have h := shellTrace_eq μ (id : L2Vec d → L2Vec d) a ha contDiff_id
  simp only [traceField_id,id_eq,real_inner_self_eq_norm_sq,integral_mul_const] at h
  rw [← h,mul_comm]

include μ in
theorem shell_trace_lower (Φ : L2Vec d → L2Vec d) (hΦ : ContDiff ℝ 1 Φ)
    (a α b : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hflux : ∀ x, a < ‖x‖^2 → ‖x‖^2 < 1 → α * ‖x‖^2 ≤ ⟪Φ x,x⟫)
    (htrace : ∀ x, ‖x‖ ≤ 1 → traceField Φ x ≤ b) :
    (d:ℝ)*α ≤ b := by
  let η : L2Vec d → ℝ := shellCutoff a
  let w : L2Vec d → ℝ := shellWeight a
  have hη : Integrable η μ :=
    (shellCutoff_contDiff a).continuous.integrable_of_hasCompactSupport (shellCutoff_compact a ha'.le)
  have hηtr : Integrable (fun x => η x * traceField Φ x) μ :=
    ((shellCutoff_contDiff a).continuous.mul (traceField_continuous Φ hΦ)).integrable_of_hasCompactSupport (shellCutoff_compact a ha'.le).mul_right
  have hηb : Integrable (fun x => b * η x) μ := hη.const_mul b
  have htrace' : (∫ x, η x * traceField Φ x ∂μ) ≤ b * (∫ x, η x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hηtr hηb
    intro x
    by_cases h : ‖x‖ ≤ 1
    · change η x * traceField Φ x ≤ b * η x
      rw [mul_comm b]
      exact mul_le_mul_of_nonneg_left (htrace x h) (radialCutoff_nonneg _ _ ha'.le)
    · have hz : η x = 0 := radialCutoff_zero_outer _ _ ha'.le (by nlinarith)
      simp [hz]
  have hwn : Integrable (fun x => w x * ‖x‖^2) μ :=
    ((shellWeight_continuous a).mul (continuous_norm.pow 2)).integrable_of_hasCompactSupport (shellWeight_compact a ha'.le).mul_right
  have hwflux : Integrable (fun x => w x * ⟪Φ x,x⟫) μ :=
    ((shellWeight_continuous a).mul (hΦ.continuous.inner continuous_id)).integrable_of_hasCompactSupport (shellWeight_compact a ha'.le).mul_right
  have hflux' : α * (∫ x, w x * ‖x‖^2 ∂μ) ≤ (∫ x, w x * ⟪Φ x,x⟫ ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono (hwn.const_mul α) hwflux
    intro x
    by_cases hi : a < ‖x‖^2
    · by_cases ho : ‖x‖^2 < 1
      · have h := mul_le_mul_of_nonneg_left (hflux x hi ho) (radialWeight_nonneg a (‖x‖^2) ha'.le)
        change w x * (α * ‖x‖^2) ≤ _ at h
        convert h using 1; ring
      · have hz : w x = 0 := radialWeight_zero_outer _ _ ha'.le (le_of_not_gt ho)
        simp [hz]
    · have hz : w x = 0 := radialWeight_zero_inner _ _ ha'.le (le_of_not_gt hi)
      simp [hz]
  have heq : (∫ x, η x * traceField Φ x ∂μ) = ∫ x, w x * ⟪Φ x,x⟫ ∂μ :=
    shellTrace_eq μ Φ a ha'.le hΦ
  have hmoment : (∫ x, w x * ‖x‖^2 ∂μ) = (d:ℝ) * ∫ x, η x ∂μ :=
    shellMoment_eq μ a ha'.le
  rw [hmoment,← heq] at hflux'
  have hp : 0 < ∫ x, η x ∂μ := shellCutoff_integral_pos μ a ha ha'
  apply (mul_le_mul_right hp).mp
  calc
    (d:ℝ) * α * (∫ x, η x ∂μ) = α * ((d:ℝ) * ∫ x, η x ∂μ) := by ring
    _ ≤ _ := hflux'.trans htrace'

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.shellCutoff_contDiff
#print axioms FarmerJohnson.IntegralBlock.shellWeight_continuous
#print axioms FarmerJohnson.IntegralBlock.shellCutoff_grad
#print axioms FarmerJohnson.IntegralBlock.shellCutoff_compact
#print axioms FarmerJohnson.IntegralBlock.shellWeight_compact
#print axioms FarmerJohnson.IntegralBlock.shellCutoff_integral_pos
#print axioms FarmerJohnson.IntegralBlock.shellTrace_eq
#print axioms FarmerJohnson.IntegralBlock.shellMoment_eq
#print axioms FarmerJohnson.IntegralBlock.shell_trace_lower

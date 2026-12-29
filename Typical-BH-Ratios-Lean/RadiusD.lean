import RadialLaw
namespace TypicalBH
open Radial MeasureTheory Real ProbabilityTheory Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι]
scoped instance realCoeffMeasurable : MeasurableSpace (EuclideanSpace ℝ ι) :=
  borel (EuclideanSpace ℝ ι)
scoped instance realCoeffBorel : BorelSpace (EuclideanSpace ℝ ι) := ⟨rfl⟩

lemma mgfRadiusD (ι : Type) [Fintype ι] {t : ℝ} (ht : t < 1) :
    mgf (fun a => ‖a‖^2) (gaussian (EuclideanSpace ℝ ι)) t =
      (1/(1-t)) ^ ((Fintype.card ι:ℝ)/2) := by
  have hp := sub_pos.mpr ht
  unfold mgf gaussian law
  rw [integral_withDensity_eq_integral_toReal_smul
    (f := fun x : EuclideanSpace ℝ ι => gaussianWeight (Module.finrank ℝ (EuclideanSpace ℝ ι)) ‖x‖)
      ((measurable_weight _).comp measurable_norm)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have heq (x : EuclideanSpace ℝ ι) : (gaussianWeight (Module.finrank ℝ (EuclideanSpace ℝ ι)) ‖x‖).toReal • exp (t*‖x‖^2) = exp (-‖x‖^2+t*‖x‖^2) / π ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι):ℝ)/2) := by
    rw [gaussianWeight, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_mul_eq_mul_div, ← exp_add]
  simp_rw [heq]
  have h (a : EuclideanSpace ℝ ι) : -(‖a‖^2) + t * ‖a‖^2 = -(1-t)*‖a‖^2 := by ring
  simp_rw [h]
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm hp,
    finrank_euclideanSpace, ← Real.div_rpow (by positivity) pi_pos.le,
    show π / (1-t) / π = 1/(1-t) by field_simp [pi_ne_zero]]

theorem radiusD [Nonempty ι] {ε : ℝ} (he : 0 < ε) :
    (gaussian (EuclideanSpace ℝ ι)).real {a | ε < |2*‖a‖^2 / (Fintype.card ι:ℝ) - 1|} ≤
      2 / ((Fintype.card ι:ℝ)*ε^2) := by
  let N := (Fintype.card ι : ℝ)
  let X := fun a : EuclideanSpace ℝ ι => ‖a‖^2
  let μ := gaussian (EuclideanSpace ℝ ι)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hi : 0 ∈ interior (integrableExpSet X μ) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    exact mgf_pos_iff.mp ((mgfRadiusD ι ht).symm ▸ (by positivity : 0 < (1/(1-t))^((Fintype.card ι:ℝ)/2)))
  have hcg : cgf X μ =ᶠ[𝓝 0] fun t => N/2 * (-log (1-t)) := by
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    unfold cgf X μ
    rw [mgfRadiusD ι ht, log_rpow (by positivity), one_div, log_inv]
  have hd : deriv (cgf X μ) =ᶠ[𝓝 0] fun t => N/2 / (1-t) := by
    refine hcg.deriv.trans ?_
    filter_upwards [gt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    have h := (((hasDerivAt_id' t).const_sub 1).log (sub_pos.mpr ht).ne').neg.const_mul (N/2)
    exact h.deriv.trans (by ring)
  have hm : ∫ a, X a ∂μ = N/2 := by
    simpa using (deriv_cgf_zero hi).symm.trans hd.eq_of_nhds
  have hv : variance X μ = N/2 := by
    have hh := iteratedDeriv_two_cgf_eq_integral hi
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd.deriv.eq_of_nhds] at hh
    have hd2 := (hasDerivAt_const (0:ℝ) (N/2)).div ((hasDerivAt_id' (0:ℝ)).const_sub 1) (by norm_num)
    change HasDerivAt (fun t : ℝ => N/2 / (1-t)) _ 0 at hd2
    rw [hd2.deriv, deriv_cgf_zero hi] at hh
    rw [variance_eq_integral (show Measurable X by unfold X; fun_prop).aemeasurable]
    simpa using hh.symm
  have hx : MemLp X 2 μ := memLp_of_mem_interior_integrableExpSet hi 2
  have h := meas_ge_le_variance_div_sq hx (show 0 < ε*N/2 by positivity)
  rw [hm,hv] at h
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine (measure_mono ?_).trans (h.trans_eq ?_)
  · intro a ha
    change ε < |2*X a / N - 1| at ha
    rw [show 2*X a / N - 1 = |(2:ℝ)| * (X a - N/2) / N by rw [abs_of_pos (by norm_num)]; field_simp,
      abs_div, abs_mul, abs_abs, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ)<2),
      lt_div_iff₀ hn] at ha
    change ε*N/2 ≤ |X a - N/2|
    linarith
  · congr 1
    change N/2/(ε*N/2)^2 = 2/(N*ε^2)
    field_simp
#print axioms radiusD
end
end TypicalBH

import Upper67
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real AddCircle Set
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}

set_option maxHeartbeats 1100000 in
theorem angular_zero68 (j : Fin n) (f g : (Fin n → UnitAddCircle) → ℝ)
    (_cf : Continuous f) (cg : Continuous g)
    (hd : ∀ x, HasDerivAt (fun s : ℝ => f (x + Pi.single j (s : UnitAddCircle))) (g x) 0) :
    (∫ x, g x ∂Measure.pi (fun _ => haarAddCircle)) = 0 := by
  let μ : Measure (Fin n → UnitAddCircle) := Measure.pi (fun _ => haarAddCircle)
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let d := fun s : ℝ => (Pi.single j (s : UnitAddCircle) : Fin n → UnitAddCircle)
  have cd : Continuous d := by
    apply continuous_pi
    intro i
    by_cases h : i = j
    · subst i
      simp only [d,Pi.single_eq_same]
      exact AddCircle.continuous_mk' _
    simp only [d,Pi.single_eq_of_ne h]
    exact continuous_const
  let F := fun x s => g (x + d s)
  have cF : Continuous F.uncurry := cg.comp (continuous_fst.add (cd.comp continuous_snd))
  have h0 (x) : (∫ s, F x s ∂ν) = 0 := by
    have he (s : ℝ) : HasDerivAt (fun t => f (x + d t)) (F x s) s := by
      have h := hd (x + d s)
      have h' : HasDerivAt (fun t => f (x + d s + d (t-s))) (F x s * 1) s := by
        have h0 : HasDerivAt (fun t => f (x + d s + d t)) (F x s) (s-s) := by
          rw [sub_self]; exact h
        exact h0.comp (h := fun t => t-s) s ((hasDerivAt_id' s).sub_const s)
      rw [mul_one] at h'
      convert h' using 1
      funext t
      have eq : d (t-s) = d t - d s := by
        ext i
        by_cases hi : i = j
        · subst i; simp [d,AddCircle.coe_sub]
        simp [d,Pi.single_eq_of_ne hi]
      rw [eq,add_assoc,add_sub_cancel]
    have c : Continuous (F x) := cg.comp (continuous_const.add cd)
    have e0 : d 0 = 0 := by simp [d]
    have e1 : d 1 = 0 := by unfold d; rw [show ((1:ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period _,Pi.single_zero]
    unfold ν
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => he s) (c.intervalIntegrable _ _),
      e1,e0,sub_self]
  have h1 (s) : (∫ x, F x s ∂μ) = ∫ x, g x ∂μ := shift_haar65 (d s) g cg
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image cg.norm.continuousOn
  have hi : Integrable F.uncurry (μ.prod ν) := by
    apply (integrable_const C).mono' cF.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun u => hC ⟨u.1 + d u.2,mem_univ _,rfl⟩
  have h := integral_integral_swap (f := F) hi
  simp_rw [h0,h1] at h
  simpa [ν,measureReal_def] using h.symm

#print axioms angular_zero68
end Helson

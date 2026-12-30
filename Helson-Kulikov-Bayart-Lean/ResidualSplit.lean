import MarginalRemainder
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem residual_split_weight (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1)) {w : ℂ} (hw : ‖w‖ < 1)
    (W : ℂ → ℝ)
    (hi : Integrable (fun y => W (y i) * ‖(polyVector hp hk P - coordSlice hp i
      (concreteKernel hp hk hw) (centerVector hp hk P i w) : DiskHilbert (n+1) p) y‖^2)
        (bergmanLaw (n+1) p)) :
    (∫ y, W (y i) * ‖(polyVector hp hk P - coordSlice hp i
      (concreteKernel hp hk hw) (centerVector hp hk P i w) : DiskHilbert (n+1) p) y‖^2
      ∂bergmanLaw (n+1) p) =
    ∫ z, W z * (∫ y, ‖mazur κ (eval (Function.update y i z) P) -
      rawKernel p κ w z * mazur κ (analyticSlice p κ P i w 0 y)‖^2
      ∂bergmanLaw (n+1) p) ∂bergman p := by
  letI := bergman_probability hp
  letI := bergman_law_probability (n+1) hp
  let μ := bergmanLaw (n+1) p
  let ν := bergman p
  let T := fun x : (Fin (n+1) → ℂ) × ℂ => Function.update x.1 i x.2
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have ht : MeasurePreserving T (μ.prod ν) μ := hfst.comp (swap_coord_preserving hp i)
  let G := polyVector hp hk P
  let B := concreteKernel hp hk hw
  let u := centerVector hp hk P i w
  let R := G - coordSlice hp i B u
  let f := fun y : Fin (n+1) → ℂ => W (y i) * ‖mazur κ (eval y P) -
    rawKernel p κ w (y i) * mazur κ (analyticSlice p κ P i w 0 y)‖^2
  have eq : (fun y => W (y i) * ‖R y‖^2) =ᵐ[μ] f := by
    have eG : ⇑G =ᵐ[μ] mazurPoly κ P := (mazur_mem hp hk P).coeFn_toLp
    have eB : ∀ᵐ y ∂μ, B (y i) = rawKernel p κ w (y i) :=
      (bergman_coordinate hp i).quasiMeasurePreserving.ae (concrete_kernel_ae hp hk hw)
    filter_upwards [Lp.coeFn_sub G (coordSlice hp i B u),eG,eB,coord_ae hp i B u,
      centerVector_ae hp hk P i w] with y h a b c d
    unfold R f
    rw [h,Pi.sub_apply,a,c,b]
    unfold u
    rw [d] <;> rfl
  have hf : Integrable f μ := hi.congr eq
  have he := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable f (Measure.map T (μ.prod ν)) by
      rw [ht.map_eq]; exact hf.aestronglyMeasurable)
  rw [ht.map_eq] at he
  have hit := (ht.integrable_comp hf.aestronglyMeasurable).mpr hf
  refine (integral_congr_ae eq).trans (he.trans ((integral_prod_symm _ hit).trans ?_))
  simp only [Function.comp_apply,T,f,Function.update_self,analyticSlice,Function.update_idem,
    integral_const_mul]
  rfl

theorem residual_split (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖polyVector hp hk P - coordSlice hp i (concreteKernel hp hk hw)
      (centerVector hp hk P i w)‖^2 =
    ∫ z, (∫ y, ‖mazur κ (eval (Function.update y i z) P) -
      rawKernel p κ w z * mazur κ (analyticSlice p κ P i w 0 y)‖^2
      ∂bergmanLaw (n+1) p) ∂bergman p := by
  letI := bergman_law_probability (n+1) hp
  let R := polyVector hp hk P - coordSlice hp i (concreteKernel hp hk hw)
    (centerVector hp hk P i w)
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp R).aestronglyMeasurable).mp
    (Lp.memLp R)
  rw [lp_sq_integral]
  simpa only [one_mul] using residual_split_weight hp hk P i hw (fun _ => 1) (hi.const_mul 1)

#print axioms residual_split_weight
#print axioms residual_split
end Helson

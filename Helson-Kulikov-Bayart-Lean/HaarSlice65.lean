import SlicePoly65
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {r : ℝ}

theorem shift_haar65 (d : Fin n → UnitAddCircle) (f : (Fin n → UnitAddCircle) → ℝ)
    (cf : Continuous f) :
    (∫ x, f (fun i => x i + d i) ∂Measure.pi (fun _ : Fin n => haarAddCircle)) =
      ∫ x, f x ∂Measure.pi (fun _ : Fin n => haarAddCircle) := by
  let μ : Measure (Fin n → UnitAddCircle) := Measure.pi (fun _ : Fin n => haarAddCircle)
  have h : MeasurePreserving (fun x i => x i + d i) μ μ :=
    measurePreserving_pi (fun _ => haarAddCircle) (fun _ => haarAddCircle)
      (f := fun i t => t + d i) (fun i => measurePreserving_add_right haarAddCircle (d i))
  have he := integral_map (μ := μ) h.measurable.aemeasurable cf.aestronglyMeasurable
  rw [h.map_eq] at he
  exact he.symm

set_option maxHeartbeats 900000 in
theorem haar_update65 (hr : 1 ≤ r) {P : MvPolynomial (Fin n) ℂ}
    (hm : P.IsHomogeneous m) (j : Fin n) (t : ℂ) :
    (∫ x : Fin n → UnitAddCircle, ‖eval (Function.update (fun i => unit64 (x i)) j t) P‖^r
      ∂Measure.pi (fun _ => haarAddCircle)) =
    ∫ x : Fin n → UnitAddCircle, ‖eval (Function.update (fun i => unit64 (x i)) j
      (t*unit64 (x j))) P‖^r ∂Measure.pi (fun _ => haarAddCircle) := by
  let μ : Measure (Fin n → UnitAddCircle) := Measure.pi (fun _ : Fin n => haarAddCircle)
  let F := fun (x : Fin n → UnitAddCircle) (u : UnitAddCircle) =>
    ‖eval (Function.update (fun i => unit64 (x i)) j (t*unit64 u)) P‖^r
  let G := fun (x : Fin n → UnitAddCircle) (u : UnitAddCircle) => F x (x j + u)
  let H := fun x : Fin n → UnitAddCircle => ‖eval (Function.update (fun i => unit64 (x i)) j t) P‖^r
  have cu : Continuous unit64 := (fourier 1).continuous
  have cf : Continuous F.uncurry := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (zero_le_one.trans hr))
    apply Continuous.norm
    apply P.continuous_eval.comp
    apply continuous_pi
    intro i
    by_cases h : i = j
    · subst i
      simp only [Function.update_self]
      exact continuous_const.mul (cu.comp continuous_snd)
    simp only [Function.update_of_ne h]
    exact cu.comp ((continuous_apply i).comp continuous_fst)
  have cg : Continuous G.uncurry := by
    have hc : Continuous (fun a : (Fin n → UnitAddCircle) × UnitAddCircle => (a.1,a.1 j + a.2)) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry,G] using cf.comp hc
  have cx : Continuous (fun x => F x (x j)) := by
    have hc : Continuous (fun x : Fin n → UnitAddCircle => (x,x j)) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry] using cf.comp hc
  have cy (u : UnitAddCircle) : Continuous (fun x => F x u) := by
    have hc : Continuous (fun x : Fin n → UnitAddCircle => (x,u)) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry] using cf.comp hc
  have ig : Integrable G.uncurry (μ.prod haarAddCircle) :=
    cg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have iF : Integrable F.uncurry (μ.prod haarAddCircle) :=
    cf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hG (u : UnitAddCircle) : (∫ x, G x u ∂μ) = ∫ x, F x (x j) ∂μ := by
    let d := Function.update (fun _ : Fin n => (0:UnitAddCircle)) j u
    refine Eq.trans ?_ (shift_haar65 d (fun x => F x (x j))
      cx)
    apply integral_congr_ae
    filter_upwards with x
    have e : Function.update (fun i => unit64 (x i + d i)) j (t*unit64 (x j + d j)) =
        Function.update (fun i => unit64 (x i)) j (t*unit64 (x j + u)) := by
      funext i
      by_cases h : i = j
      · subst i; simp [d]
      simp [d,h]
    unfold G F
    rw [e]
  have hF (u : UnitAddCircle) : (∫ x, F x u ∂μ) = ∫ x, H x ∂μ := by
    rw [← shift_haar65 (fun _ : Fin n => u) (fun x => F x u)
      (cy u)]
    apply integral_congr_ae
    filter_upwards with x
    have e : Function.update (fun i => unit64 (x i+u)) j (t*unit64 u) =
        fun i => unit64 u * Function.update (fun i => unit64 (x i)) j t i := by
      funext i
      by_cases h : i = j
      · subst i; simp [mul_comm]
      simp only [Function.update_of_ne h,unit64,fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
      ring
    unfold F H
    rw [e,homogeneous_eval61 hm,norm_mul,norm_pow,norm_unit64,one_pow,one_mul]
  have h (x) : (∫ u, G x u ∂haarAddCircle) = ∫ u, F x u ∂haarAddCircle :=
    integral_add_left_eq_self (μ := haarAddCircle) (F x) (x j)
  have hh := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall h)
  rw [integral_integral_swap (f := G) ig,integral_integral_swap (f := F) iF] at hh
  simp_rw [hG,hF] at hh
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
  exact hh.symm

theorem haar_slice65 (hr : 1 ≤ r) {P : MvPolynomial (Fin n) ℂ}
    (hm : P.IsHomogeneous m) (j : Fin n) (t : ℝ) :
    haarMass64 r (slicePoly65 P j (t:ℂ)) =
    ∫ x : Fin n → UnitAddCircle, ‖eval (Function.update (fun i => unit64 (x i)) j
      ((t:ℂ)*unit64 (x j))) P‖^r ∂Measure.pi (fun _ => haarAddCircle) := by
  simp_rw [haarMass64,slice_eval65]
  exact haar_update65 hr hm j t

#print axioms haar_slice65
end Helson

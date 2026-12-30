import RotationReduction
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
variable {n : ℕ} {p κ : ℝ}

def rawZ (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (i : Fin n) (w : ℂ)
    (y : Fin n → ℂ) (z : ℂ) :=
  mazur κ (eval (Function.update y i z) P) -
    rawKernel p κ w z * mazur κ (analyticSlice p κ P i w 0 y)

def putCoord (i : Fin n) (x : (Fin n → ℂ) × ℂ) := Function.update x.1 i x.2

theorem put_preserving (hp : 1 < p) (i : Fin n) :
    MeasurePreserving (putCoord i) ((bergmanLaw n p).prod (bergman p)) (bergmanLaw n p) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have hfst : MeasurePreserving Prod.fst ((bergmanLaw n p).prod (bergman p)) (bergmanLaw n p) :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact hfst.comp (swap_coord_preserving hp i)

theorem put_sq (hp : 1 < p) (i : Fin n) (G : DiskHilbert n p)
    (Z : (Fin n → ℂ) → ℂ → ℂ)
    (he : ∀ᵐ x ∂(bergmanLaw n p).prod (bergman p), G (putCoord i x) = Z x.1 x.2) :
    Integrable (fun y => ∫ z, ‖Z y z‖^2 ∂bergman p) (bergmanLaw n p) ∧
    ‖G‖^2 = ∫ y, (∫ z, ‖Z y z‖^2 ∂bergman p) ∂bergmanLaw n p := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let μ := (bergmanLaw n p).prod (bergman p)
  let f := fun y => ‖G y‖^2
  have hf : Integrable f (bergmanLaw n p) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)
  have ht := put_preserving hp i
  have hm := integral_map ht.measurable.aemeasurable (show AEStronglyMeasurable f
    (Measure.map (putCoord i) μ) by unfold μ; rw [ht.map_eq]; exact hf.aestronglyMeasurable)
  unfold μ at hm
  rw [ht.map_eq] at hm
  have eq : f ∘ putCoord i =ᵐ[μ] fun x => ‖Z x.1 x.2‖^2 := by
    filter_upwards [he] with x hx
    simp only [Function.comp_apply,f,hx]
  have hi := ((ht.integrable_comp hf.aestronglyMeasurable).mpr hf).congr eq
  refine ⟨hi.integral_prod_left,?_⟩
  rw [lp_sq_integral]
  exact hm.trans ((integral_congr_ae eq).trans (integral_prod _ hi))

variable (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) (R H : ℝ)

theorem put_residual (i : Fin (n+1)) :
    ∀ᵐ x ∂(bergmanLaw (n+1) p).prod (bergman p),
    (paperClock hp hk P hn hw R H).residual hp (polyVector hp hk P) i (putCoord i x) =
      rawZ p κ P i (w i) x.1 x.2 := by
  let G := polyVector hp hk P
  let B := concreteKernel hp hk (hw i)
  let u := centerVector hp hk P i (w i)
  let μ := bergmanLaw (n+1) p
  have eG : ⇑G =ᵐ[μ] mazurPoly κ P := (mazur_mem hp hk P).coeFn_toLp
  have eB : ∀ᵐ y ∂μ, B (y i) = rawKernel p κ (w i) (y i) :=
    (bergman_coordinate hp i).quasiMeasurePreserving.ae (concrete_kernel_ae hp hk (hw i))
  have e : ∀ᵐ y ∂μ, (G - coordSlice hp i B u : DiskHilbert (n+1) p) y =
      mazurPoly κ P y - rawKernel p κ (w i) (y i)*mazur κ (analyticSlice p κ P i (w i) 0 y) := by
    filter_upwards [Lp.coeFn_sub G (coordSlice hp i B u),eG,eB,coord_ae hp i B u,
      centerVector_ae hp hk P i (w i)] with y h a b c d
    rw [h,Pi.sub_apply,a,c,b]
    unfold u
    rw [d]
  filter_upwards [(put_preserving hp i).quasiMeasurePreserving.ae e] with x hx
  refine hx.trans ?_
  simp only [putCoord,rawZ,mazurPoly,analyticSlice,Function.update_self,Function.update_idem]

theorem rotation_split (C : ℝ)
    (h : ∀ i, ∀ X : ℝ, 0 ≤ X → ∀ θ y,
      let Z := rawZ p κ P i (w i) y
      (∫ z in (paperClock hp hk P hn hw R H).innerSet (clock H X),
        ‖Z z - Z (turn θ z)‖^2 ∂bergman p) ≤
          C * fracGap κ (exp X) θ * (∫ z, ‖Z z‖^2 ∂bergman p)) :
    (paperClock hp hk P hn hw R H).rotationControl hp (polyVector hp hk P) κ C := by
  intro i X hX θ B
  letI := bergman_law_probability (n+1) hp
  letI := bergman_probability hp
  let a := paperClock hp hk P hn hw R H
  let U := a.residual hp (polyVector hp hk P) i
  let Z := rawZ p κ P i (w i)
  let S := a.innerSet (clock H X)
  have ms : MeasurableSet S := a.inner_meas _
  let v := axisTurn i θ
  let V := U - turnOp hp v U
  let Q := fun y => S.indicator (fun z => Z y z - Z y (turn θ z))
  have e := put_residual hp hk P hn hw R H i
  let T := Prod.map (id : (Fin (n+1) → ℂ) → _) (turn θ)
  let μ := (bergmanLaw (n+1) p).prod (bergman p)
  have mt : MeasurePreserving T μ μ :=
    (MeasurePreserving.id (bergmanLaw (n+1) p)).prod (turn_bergman p θ)
  have er : ∀ᵐ x ∂μ, (B - turnOp hp v B : DiskHilbert (n+1) p) (putCoord i x) =
      Q x.1 x.2 := by
    have mm : MeasurableSet ((fun y : Fin (n+1) → ℂ => y i) ⁻¹' S) := ms.preimage (measurable_pi_apply i)
    have mp := (put_preserving hp i).quasiMeasurePreserving
    have eq : B - turnOp hp v B = cutMap mm V := by
      change coordCut i ms U - turnOp hp v (coordCut i ms U) = _
      rw [a.inner_rotate,← map_sub]
      rfl
    rw [eq]
    filter_upwards [mp.ae (mask_ae mm V),mp.ae (Lp.coeFn_sub U (turnOp hp v U)),
      mp.ae (turn_ae hp v U),e,mt.quasiMeasurePreserving.ae e] with x h1 h2 h3 h4 h5
    have es : spin v (putCoord i x) = putCoord i (T x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [spin,v,axisTurn,putCoord,T,turn]
      · simp [spin,v,axisTurn,putCoord,T,hj]
    rw [h1]
    have hs : putCoord i x ∈ (fun y : Fin (n+1) → ℂ => y i) ⁻¹' S ↔ x.2 ∈ S := by
      simp [putCoord]
    unfold Q
    by_cases hz : x.2 ∈ S
    · rw [indicator_of_mem (hs.mpr hz),indicator_of_mem hz]
      refine h2.trans ?_
      rw [Pi.sub_apply,h3,Function.comp_apply,es]
      exact congrArg₂ (· - ·) h4 h5
    · rw [indicator_of_not_mem (not_imp_not.mpr hs.mp hz),indicator_of_not_mem hz]
  obtain ⟨iu,eu⟩ := put_sq hp i U Z e
  obtain ⟨ib,eb⟩ := put_sq hp i (B-turnOp hp v B) Q er
  change ‖B-turnOp hp v B‖^2 ≤ C*‖U‖^2*fracGap κ (exp X) θ
  rw [eb,eu,mul_right_comm C,← integral_const_mul]
  apply integral_mono ib (iu.const_mul _)
  intro y
  refine Eq.trans_le ?_ (h i X hX θ y)
  rw [← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [Q,Set.indicator,hz,Z]

#print axioms rotation_split
end Helson

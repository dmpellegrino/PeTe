import Weighted62
import Integrated61
noncomputable section
namespace Helson
open MeasureTheory Real

theorem jensen62 {n : ℕ} {p : ℝ} (hp : 1 < p)
    {F : (Fin n → ℂ) × (Fin n → ℂ) → ℝ} {a : (Fin n → ℂ) → ℝ}
    (cf : Continuous F) (nf : ∀ u, 0 ≤ F u) (ca : Continuous a) (na : ∀ x, 0 ≤ a x)
    (ma : ∫ x, a x ∂bergmanLaw n p = 1) (mf : ∀ x, (∫ y, F (x,y) ∂bergmanLaw n p) = a x)
    (he : Integrable (fun u => ent (F u) (∏ j, diskV p (u.2 j))) ((bergmanLaw n p).prod (bergmanLaw n p)))
    (cb : Continuous (fun y => ∫ x, F (x,y) ∂bergmanLaw n p)) :
    (∫ x, jointDeficit p (fun y => F (x,y)) + a x * log (a x) ∂bergmanLaw n p) ≤
      jointDeficit p (fun y => ∫ x, F (x,y) ∂bergmanLaw n p) := by
  let μ := bergmanLaw n p
  letI : IsProbabilityMeasure μ := bergman_law_probability n hp
  let E := fun x y => ent (F (x,y)) (∏ j, diskV p (y j))
  let c := (n:ℝ) * (p/(p-1))
  let L := fun x y => F (x,y)*log (a x)
  let b := fun y => ∫ x, F (x,y) ∂μ
  have ify (x) : Integrable (fun y => F (x,y)) μ :=
    joint_cont_integrable hp (cf.comp (continuous_const.prodMk continuous_id))
  have ifx (y) : Integrable (fun x => F (x,y)) μ :=
    joint_cont_integrable hp (cf.comp (continuous_id.prodMk continuous_const))
  have ia : Integrable (fun x => a x*log (a x)) μ :=
    joint_cont_integrable hp (continuous_mul_log.comp ca)
  have il : Integrable L.uncurry (μ.prod μ) := by
    have ml : Measurable L.uncurry := cf.measurable.mul (ca.measurable.comp measurable_fst).log
    apply (integrable_prod_iff ml.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun x => (ify x).mul_const (log (a x))),?_⟩
    apply ia.norm.congr
    filter_upwards with x
    change ‖a x*log (a x)‖ = ∫ y, ‖F (x,y)*log (a x)‖ ∂μ
    simp_rw [norm_mul,Real.norm_of_nonneg (nf _),integral_mul_const]
    rw [Real.norm_of_nonneg (na _),mf]
  have hz : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, a x = 0 → F (x,y) = 0 := by
    have hme : MeasurableSet {u : (Fin n → ℂ) × (Fin n → ℂ) | a u.1 = 0 → F (u.1,u.2) = 0} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_eq_fun (ca.measurable.comp measurable_fst) measurable_const).compl.union
        (measurableSet_eq_fun cf.measurable measurable_const)
    apply (Measure.ae_ae_comm (p := fun x y => a x = 0 → F (x,y) = 0) hme).mp
    filter_upwards with x
    by_cases hx : a x = 0
    · have h := (integral_eq_zero_iff_of_nonneg (fun y => nf (x,y)) (ify x)).mp ((mf x).trans hx)
      filter_upwards [h] with y hy
      exact fun _ => hy
    · exact Filter.Eventually.of_forall fun _ h => (hx h).elim
  have ie : Integrable (fun x => -(∫ y, E x y ∂μ)) μ := he.integral_prod_left.neg
  have ie' := ie.sub (integrable_const c)
  change Integrable (fun x => -(∫ y, E x y ∂μ) - c) μ at ie'
  have el (x) : a x * log (a x) = ∫ y, L x y ∂μ := by
    unfold L
    rw [integral_mul_const,mf]
  change (∫ x, -(∫ y, E x y ∂μ) - c + a x*log (a x) ∂μ) ≤
    -(∫ y, ent (b y) (∏ j, diskV p (y j)) ∂μ) - c
  rw [integral_add ie' ia,integral_sub ie (integrable_const c),integral_neg,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    integral_integral_swap (f := E) he,funext el,integral_integral_swap (f := L) il]
  have hib : Integrable (fun y => ent (b y) (∏ j, diskV p (y j))) μ :=
    joint_ent_integrable hp cb (fun y => integral_nonneg fun x => nf (x,y))
  have h : (∫ y, ent (b y) (∏ j, diskV p (y j)) ∂μ) ≤
      (∫ y, ∫ x, E x y ∂μ ∂μ) - ∫ y, ∫ x, L x y ∂μ ∂μ := by
    have iey : Integrable (fun y => ∫ x, E x y ∂μ) μ := he.integral_prod_right
    have ily : Integrable (fun y => ∫ x, L x y ∂μ) μ := il.integral_prod_right
    rw [← integral_sub iey ily]
    apply integral_mono_ae hib (he.integral_prod_right.sub il.integral_prod_right)
    filter_upwards [interior_ae n hp,hz,he.prod_left_ae,il.prod_left_ae] with y hy h0 h1 h2
    exact weighted_ent62 (Finset.prod_pos fun j _ => diskV_pos p (hy j)) na
      (fun x => nf (x,y)) h0 (joint_cont_integrable hp ca) ma (ifx y) h1 h2
  linarith only [h]

#print axioms jensen62
end Helson

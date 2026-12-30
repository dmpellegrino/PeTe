import Integrated61
noncomputable section
namespace Helson
open MeasureTheory
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

theorem transport62 {F : (Fin n → ℂ) → ℝ} (hp : 1 < p)
    (cq : Continuous q) (hq : ∀ x, 0 ≤ q x) (S : Finset (Fin n))
    (mF : Measurable F) (hF : ∀ x y, F (mask61 S x y) = F x)
    (hi : Integrable (fun x => marg61 p q S x * F x) (bergmanLaw n p)) :
    Integrable (fun x => q x * F x) (bergmanLaw n p) ∧
    (∫ x, q x * F x ∂bergmanLaw n p) = ∫ x, marg61 p q S x * F x ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let f := fun x => q x * F x
  let g := fun x y => q (mask61 S x y) * F x
  have mf : Measurable f := cq.measurable.mul mF
  have mg : Measurable g.uncurry := (cq.measurable.comp
    (mask61_cont S).measurable).mul (mF.comp measurable_fst)
  have h := mask61_preserving hp S
  have eq : f ∘ (mask61 S).uncurry = g.uncurry := by
    funext v
    simp only [Function.comp_apply,Function.uncurry,f,g,hF]
  have ig : Integrable g.uncurry (μ.prod μ) := by
    apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      have c : Continuous (mask61 S x) :=
        (mask61_cont S).comp (continuous_const.prodMk continuous_id)
      exact (joint_cont_integrable hp (cq.comp c)).mul_const (F x)
    · change Integrable (fun x => ∫ y, ‖g x y‖ ∂μ) μ
      have e (x) : (∫ y, ‖g x y‖ ∂μ) = ‖marg61 p q S x * F x‖ := by
        simp only [g,norm_mul,Real.norm_of_nonneg (hq _),integral_mul_const,
          Real.norm_of_nonneg (marg61_nonneg p hq S x)]
        rfl
      simp_rw [e]
      exact hi.norm
  have he := integral_map h.measurable.aemeasurable (mf.aestronglyMeasurable
    (μ := Measure.map (mask61 S).uncurry ((bergmanLaw n p).prod (bergmanLaw n p))))
  rw [h.map_eq] at he
  refine ⟨(h.integrable_comp mf.aestronglyMeasurable).mp (eq.symm ▸ ig),?_⟩
  refine he.trans ?_
  change (∫ v, (f ∘ (mask61 S).uncurry) v ∂μ.prod μ) = _
  rw [eq,integral_prod _ ig]
  simp only [Function.uncurry,g,integral_mul_const]
  rfl

theorem marg61_mask62 (p : ℝ) (q : (Fin n → ℂ) → ℝ) (S : Finset (Fin n)) (x y) :
    marg61 p q S (mask61 S x y) = marg61 p q S x := by
  have e (z) : mask61 S (mask61 S x y) z = mask61 S x z := by
    funext i
    by_cases hi : i ∈ S <;> simp [mask61,hi]
  unfold marg61
  simp_rw [e]

theorem marg_transport62 {F : ℝ → ℝ} (hp : 1 < p) (cq : Continuous q)
    (hq : ∀ x, 0 ≤ q x) (S : Finset (Fin n)) (mF : Measurable F)
    (hi : Integrable (fun x => marg61 p q S x * F (marg61 p q S x)) (bergmanLaw n p)) :
    Integrable (fun x => q x * F (marg61 p q S x)) (bergmanLaw n p) ∧
    (∫ x, q x * F (marg61 p q S x) ∂bergmanLaw n p) =
      ∫ x, marg61 p q S x * F (marg61 p q S x) ∂bergmanLaw n p :=
  transport62 hp cq hq S (mF.comp (marg61_cont hp cq S).measurable)
    (fun x y => congrArg F (marg61_mask62 p q S x y)) hi

#print axioms marg_transport62
end Helson

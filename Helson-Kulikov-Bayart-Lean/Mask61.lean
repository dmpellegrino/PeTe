import Average60
noncomputable section
namespace Helson
open MeasureTheory Set
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ} {S T : Finset (Fin n)}

def mask61 (S : Finset (Fin n)) (x y : Fin n → ℂ) := fun i => if i ∈ S then x i else y i

def marg61 (p : ℝ) (q : (Fin n → ℂ) → ℝ) (S : Finset (Fin n)) (x : Fin n → ℂ) :=
  ∫ y, q (mask61 S x y) ∂bergmanLaw n p

theorem mask61_cont (S : Finset (Fin n)) : Continuous (mask61 S).uncurry := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ S <;> simp [Function.uncurry,mask61,h] <;> fun_prop

theorem marg61_nonneg (p : ℝ) (hq : ∀ x, 0 ≤ q x) (S : Finset (Fin n)) (x : Fin n → ℂ) :
    0 ≤ marg61 p q S x := integral_nonneg fun _ => hq _

theorem marg61_cont (hp : 1 < p) (cq : Continuous q) (S : Finset (Fin n)) :
    Continuous (marg61 p q S) := by
  letI := bergman_law_probability n hp
  have hc := cq.comp (mask61_cont S)
  unfold marg61
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x₀ 1).prod
    (isCompact_closedBall (0 : Fin n → ℂ) 1)).bddAbove_image hc.norm.continuousOn
  apply continuousAt_of_dominated (bound := fun _ => C) _ _ (integrable_const _)
  · exact Filter.Eventually.of_forall fun y =>
      (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
  · exact Filter.Eventually.of_forall fun x =>
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [interior_ae n hp] with y hy
    have h : y ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (hy i).le
    exact hC ⟨(x,y), ⟨hx,h⟩, rfl⟩

theorem mask61_preserving (hp : 1 < p) (S : Finset (Fin n)) :
    MeasurePreserving (mask61 S).uncurry ((bergmanLaw n p).prod (bergmanLaw n p))
      (bergmanLaw n p) := by
  letI := bergman_probability hp
  have m := (mask61_cont S).measurable
  refine ⟨m,?_⟩
  unfold bergmanLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  let A := fun i => if i ∈ S then s i else univ
  let B := fun i => if i ∈ S then univ else s i
  have eq : (mask61 S).uncurry ⁻¹' (univ.pi s) = (univ.pi A) ×ˢ (univ.pi B) := by
    ext v
    simp only [mem_preimage,mem_prod,mem_pi,mem_univ,true_implies,Function.uncurry,mask61]
    constructor
    · intro h
      constructor <;> intro i <;> specialize h i <;> by_cases hi : i ∈ S <;>
        simp_all [A,B]
    · rintro ⟨a,b⟩ i
      by_cases hi : i ∈ S
      · simpa [A,hi] using a i
      · simpa [B,hi] using b i
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs),eq,Measure.prod_prod,
    Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [A,B,hi]

theorem marg61_mass (hp : 1 < p) (cq : Continuous q) (S : Finset (Fin n)) :
    (∫ x, marg61 p q S x ∂bergmanLaw n p) = ∫ x, q x ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  have h := mask61_preserving hp S
  have hi := (h.integrable_comp cq.aestronglyMeasurable).mpr (joint_cont_integrable hp cq)
  have e := integral_map h.measurable.aemeasurable (cq.aestronglyMeasurable
    (μ := Measure.map (mask61 S).uncurry ((bergmanLaw n p).prod (bergmanLaw n p))))
  rw [h.map_eq] at e
  exact ((integral_prod _ hi).symm.trans e.symm)

theorem marg61_tower (hp : 1 < p) (cq : Continuous q) (h : S ⊆ T) :
    marg61 p (marg61 p q T) S = marg61 p q S := by
  funext x
  have c := cq.comp ((mask61_cont S).comp
    ((continuous_const (y := x)).prodMk (continuous_id (X := Fin n → ℂ))))
  have he (y z : Fin n → ℂ) : mask61 T (mask61 S x y) z = mask61 S x (mask61 T y z) := by
    funext i
    by_cases hi : i ∈ S
    · simp [mask61,hi,h hi]
    · simp [mask61,hi]
  unfold marg61
  simp_rw [he]
  exact marg61_mass hp c T

#print axioms marg61_tower
end Helson

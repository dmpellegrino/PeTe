import FarmerJohnson.CKLiftWeights
open scoped ENat
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

theorem finite_positive_lower {I : Type*} [Fintype I] (f : I → ℝ) (hf : ∀ i, 0 < f i)
    (δ : ℝ) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ i, ε ≤ f i := by
  classical
  have aux (A : Finset I) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ i ∈ A, ε ≤ f i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨δ,hδ,le_rfl,by simp⟩
    | @insert a A ha ih =>
      obtain ⟨ε,hε,hεδ,hA⟩ := ih
      refine ⟨min ε (f a),lt_min hε (hf a),(min_le_left _ _).trans hεδ,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hA i hi)
  obtain ⟨ε,hε,hεδ,hA⟩ := aux Finset.univ
  exact ⟨ε,hε,hεδ,fun i => hA i (Finset.mem_univ _)⟩

variable {S : Type*} [MetricSpace S] [Fintype S]

theorem finite_metric_separation (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0<ε ∧ ε≤δ ∧ ∀ x y : S, x≠y → ε≤dist x y := by
  classical
  let f (z : S × S) := if z.1=z.2 then δ else dist z.1 z.2
  have hf (z : S×S) : 0 < f z := by
    by_cases he : z.1=z.2
    · simpa [f,he] using hδ
    · simp [f,he]
  obtain ⟨ε,hε,hεδ,hf⟩ := finite_positive_lower f hf δ hδ
  refine ⟨ε,hε,hεδ,?_⟩
  intro x y hxy
  simpa [f,hxy] using hf (x,y)

theorem weighted_lift_of_event_limits
    (δ D h : ℝ) (hδ : 0<δ) (hh : 0<h)
    (hg : ∀ m : ℕ, ∃ c : ℝ, 0<c ∧
      Tendsto (fun n : ℕ => finiteEventMass (highGirthEvent S n m)) atTop (𝓝 c))
    (he : ∀ x : S, Tendsto (fun n : ℕ => finiteEventMass (badExpansionEvent S n x h)) atTop (𝓝 0)) :
    ∃ n : ℕ, 0<n ∧ ∃ P : PermutationLift S n,
      (liftGraph n P).Preconnected ∧
      (∀ x : S, fiberExpanded P x h) ∧
      (∃ ε : ℝ, 0<ε ∧ ∀ a b : LiftVertex S n, ε ≤ liftWeight δ a b) ∧
      (∀ a : LiftVertex S n, ∀ p : (liftGraph n P).Walk a a,
        p.IsCycle → D < walkWeight (liftWeight δ) p) := by
  obtain ⟨ε,hε,hεδ,hS⟩ := finite_metric_separation (S := S) δ hδ
  obtain ⟨m,hm⟩ := exists_nat_gt (D/ε)
  have hm' : D < (m:ℝ)*ε := (div_lt_iff₀ hε).mp hm
  obtain ⟨c,hc,hgc⟩ := hg m
  obtain ⟨n,hn,P,hgP,heP⟩ := large_girth_expanding_lift_of_event_limits m h c hc hgc he
  exact ⟨n,hn,P,lift_preconnected_of_fiber_expansion P h hh heP,heP,
    ⟨ε,hε,liftWeight_ge δ ε hεδ hS⟩,
    fun a p hp => lift_cycle_weight_gt P δ ε D hε hεδ hS m hm' hgP p hp⟩
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finite_positive_lower
#print axioms FarmerJohnson.CK.finite_metric_separation
#print axioms FarmerJohnson.CK.weighted_lift_of_event_limits

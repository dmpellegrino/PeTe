import FarmerJohnson.ParityL1
import FarmerJohnson.SamplingLiminf

/-! The parity cube carries its weighted ℓ₁ metric (not the default
sup metric on function spaces). Uniform measures on its parity fibers
provide the actual finite couplings required by sampling. -/
open scoped BigOperators
namespace FarmerJohnson.ParityFibers
noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] [MetricSpace V]

structure WeightedCube (V : Type*) [LinearOrder V] where
  val : Cube V

def weightedCubeEquiv (V : Type*) [LinearOrder V] : WeightedCube V ≃ Cube V where
  toFun := WeightedCube.val
  invFun := WeightedCube.mk
  left_inv u := by cases u; rfl
  right_inv _ := rfl

instance : Fintype (WeightedCube V) :=
  Fintype.ofEquiv (Cube V) (weightedCubeEquiv V).symm

instance : MetricSpace (WeightedCube V) :=
  MetricSpace.induced (l1Embedding ∘ WeightedCube.val)
    (l1Embedding_injective.comp (weightedCubeEquiv V).injective) inferInstance

theorem weightedCube_dist (u v : WeightedCube V) : dist u v = weightedDist u.val v.val :=
  l1Embedding_dist _ _

def inFiber (o x : V) (u : WeightedCube V) : Prop :=
  ∀ v, boundary u.val v = delta o v + delta x v

def fiberMass (o x : V) (u : WeightedCube V) : ℝ := by
  classical
  exact if inFiber o x u then (Fintype.card (Fiber o x):ℝ)⁻¹ else 0

omit [MetricSpace V] in
theorem fiberMass_nonneg (o x : V) (u : WeightedCube V) : 0 ≤ fiberMass o x u := by
  classical
  unfold fiberMass
  split <;> positivity

omit [MetricSpace V] in
theorem fiberMass_ne_zero_iff (o x : V) (u : WeightedCube V) :
    fiberMass o x u ≠ 0 ↔ inFiber o x u := by
  classical
  have h : (Fintype.card (Fiber o x):ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (fiber_card_pos o x)
  simp [fiberMass,h]

omit [MetricSpace V] in
def fiberEquiv (o x : V) : Fiber o x ≃ {u : WeightedCube V // inFiber o x u} where
  toFun u := ⟨⟨u.val⟩,u.property⟩
  invFun u := ⟨u.val.val,u.property⟩
  left_inv _ := rfl
  right_inv u := by rcases u with ⟨⟨u⟩,hu⟩; rfl

omit [MetricSpace V] in
theorem fiberMass_sum_one (o x : V) : ∑ u, fiberMass o x u = 1 := by
  classical
  letI : Fintype {u : WeightedCube V // inFiber o x u} :=
    Fintype.ofEquiv (Fiber o x) (fiberEquiv o x)
  have hc := Fintype.card_congr (fiberEquiv o x)
  rw [Fintype.card_subtype (inFiber o x)] at hc
  have hn : (Fintype.card (Fiber o x):ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (fiber_card_pos o x)
  simp only [fiberMass, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, ← hc, mul_inv_cancel₀ hn]

omit [MetricSpace V] in
def toggleEquiv (e : Edge V) : WeightedCube V ≃ WeightedCube V where
  toFun u := ⟨toggle e u.val⟩
  invFun u := ⟨toggle e u.val⟩
  left_inv u := (weightedCubeEquiv V).injective (toggle_involutive e u.val)
  right_inv u := (weightedCubeEquiv V).injective (toggle_involutive e u.val)

omit [MetricSpace V] in
theorem toggle_inFiber_iff (o x y : V) (hne : x ≠ y) (u : WeightedCube V) :
    inFiber o y (toggleEquiv (edgeBetween x y hne) u) ↔ inFiber o x u := by
  constructor
  · intro h
    have H := toggle_fiber (o := o) (x := y) (y := x) (edgeBetween x y hne)
      (fun z => (edgeBetween_incidence x y hne z).trans (add_comm _ _))
      ⟨(toggleEquiv (edgeBetween x y hne) u).val,h⟩
    change ∀ v, boundary (toggle (edgeBetween x y hne) (toggle (edgeBetween x y hne) u.val)) v = delta o v + delta x v at H
    rw [toggle_involutive] at H
    exact H
  · intro h
    exact toggle_fiber (edgeBetween x y hne) (edgeBetween_incidence x y hne) ⟨u.val,h⟩

omit [MetricSpace V] in
theorem fiberMass_toggle (o x y : V) (hne : x ≠ y) (u : WeightedCube V) :
    fiberMass o y (toggleEquiv (edgeBetween x y hne) u) = fiberMass o x u := by
  classical
  simp only [fiberMass, toggle_inFiber_iff o x y hne u, fiber_card_eq o x y]

/-- Every label pair has an actual nonnegative, normalized marginal
coupling supported on the edge-toggle matching (identity on diagonals). -/
theorem fiberMass_coupled (o x y : V) : ∃ γ : WeightedCube V × WeightedCube V → ℝ,
    (∀ z, 0 ≤ γ z) ∧ (∀ u, ∑ v, γ (u,v) = fiberMass o x u) ∧
    (∀ v, ∑ u, γ (u,v) = fiberMass o y v) ∧
    Sampling.expect γ (fun uv => dist uv.1 uv.2) ≤ dist x y := by
  classical
  have H : ∃ κ, FiniteCouplings.Coupling (fiberMass o x) (fiberMass o y) (dist x y) κ := by
    by_cases h : x = y
    · subst y
      exact ⟨_, FiniteCouplings.graphCoupling_valid _ _ (Equiv.refl _)
        (fiberMass_nonneg o x) (fiberMass_sum_one o x) (by simp) _ (by simp)⟩
    · let e := toggleEquiv (edgeBetween x y h)
      refine ⟨_, FiniteCouplings.graphCoupling_valid _ _ e (fiberMass_nonneg o x)
        (fiberMass_sum_one o x) (fiberMass_toggle o x y h) _ ?_⟩
      intro u _
      rw [weightedCube_dist]
      change weightedDist u.val (toggle (edgeBetween x y h) u.val) ≤ dist x y
      rw [weightedDist_toggle, edgeBetween_weight]
  obtain ⟨κ,hκ⟩ := H
  refine ⟨fun z => κ z.1 z.2, fun z => hκ.1 _ _, hκ.2.1, hκ.2.2.1, ?_⟩
  rw [Sampling.expect, Fintype.sum_prod_type]
  exact hκ.2.2.2

/-- The sum of all edge weights bounds the actual cube diameter. -/
theorem weightedCube_diameter :
    ∀ u v : WeightedCube V, dist u v ≤ ∑ e : Edge V, edgeWeight e := by
  intro u v
  rw [weightedCube_dist, weightedDist]
  exact Finset.sum_le_sum fun e _ => by split <;> simp [dist_nonneg, edgeWeight]

end
end FarmerJohnson.ParityFibers
#print axioms FarmerJohnson.ParityFibers.weightedCube_dist
#print axioms FarmerJohnson.ParityFibers.fiberMass_nonneg
#print axioms FarmerJohnson.ParityFibers.fiberMass_ne_zero_iff
#print axioms FarmerJohnson.ParityFibers.fiberMass_sum_one
#print axioms FarmerJohnson.ParityFibers.toggle_inFiber_iff
#print axioms FarmerJohnson.ParityFibers.fiberMass_toggle
#print axioms FarmerJohnson.ParityFibers.fiberMass_coupled
#print axioms FarmerJohnson.ParityFibers.weightedCube_diameter

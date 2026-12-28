import FarmerJohnson.CKEdgeRoutes
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Attained minimum route metric and isometric inclusion of the vertices. -/
namespace FarmerJohnson.CK.EdgePoint
noncomputable section
variable {V E : Type*} {len : E → ℝ}
variable (a b : E → V)
variable [MetricSpace V]

def Route.code {x y : EdgePoint V E len} : Route x y → Option (Bool × Bool)
  | .via i j => some (i,j)
  | .direct .. => none

omit [MetricSpace V] in
theorem Route.code_injective (x y : EdgePoint V E len) :
    Function.Injective (Route.code (x:=x) (y:=y)) := by
  intro r s h
  cases r <;> cases s <;> simp_all [Route.code]

instance (x y : EdgePoint V E len) : Finite (Route x y) :=
  Finite.of_injective Route.code (Route.code_injective x y)

def routeValues (x y : EdgePoint V E len) : Set ℝ := Set.range (fun r : Route x y => r.cost a b)

def metricDist (x y : EdgePoint V E len) : ℝ := sInf (routeValues a b x y)

theorem routeValues_nonempty (x y : EdgePoint V E len) :
    (routeValues a b x y).Nonempty := ⟨_,⟨.via false false,rfl⟩⟩

theorem routeValues_bddBelow (x y : EdgePoint V E len) :
    BddBelow (routeValues a b x y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨r,rfl⟩
  exact r.cost_nonneg a b

theorem metricDist_le_cost {x y : EdgePoint V E len} (r : Route x y) :
    metricDist a b x y ≤ r.cost a b :=
  csInf_le (routeValues_bddBelow a b x y) ⟨r,rfl⟩

theorem exists_route_eq (x y : EdgePoint V E len) :
    ∃ r : Route x y, r.cost a b = metricDist a b x y := by
  have hf : (routeValues a b x y).Finite := Set.finite_range _
  exact (routeValues_nonempty a b x y).csInf_mem hf

theorem metricDist_nonneg (x y : EdgePoint V E len) : 0 ≤ metricDist a b x y := by
  obtain ⟨r,hr⟩ := exists_route_eq a b x y
  rw [← hr]
  exact r.cost_nonneg a b

theorem metricDist_self (x : EdgePoint V E len) : metricDist a b x x = 0 := by
  apply le_antisymm _ (metricDist_nonneg a b x x)
  cases x with
  | vertex v =>
    simpa [Route.cost,port,access] using metricDist_le_cost a b
      (.via false false : Route (.vertex v) (.vertex v))
  | interior e t ht htl =>
    simpa [Route.cost] using metricDist_le_cost a b
      (.direct e t t ht htl ht htl : Route (.interior e t ht htl) (.interior e t ht htl))

theorem metricDist_comm (x y : EdgePoint V E len) : metricDist a b x y = metricDist a b y x := by
  have h (x y : EdgePoint V E len) : metricDist a b x y ≤ metricDist a b y x := by
    obtain ⟨r,hr⟩ := exists_route_eq a b y x
    rw [← hr,← Route.cost_reverse a b r]
    exact metricDist_le_cost a b _
  exact le_antisymm (h x y) (h y x)

theorem metricDist_triangle (he : ∀ e, dist (a e) (b e) ≤ len e) (x y z : EdgePoint V E len) :
    metricDist a b x z ≤ metricDist a b x y + metricDist a b y z := by
  obtain ⟨r,hr⟩ := exists_route_eq a b x y
  obtain ⟨s,hs⟩ := exists_route_eq a b y z
  obtain ⟨t,ht⟩ := Route.exists_comp_le a b he r s
  rw [←hr,←hs]
  exact (metricDist_le_cost a b _).trans ht

theorem eq_of_metricDist_eq_zero (x y : EdgePoint V E len) (h : metricDist a b x y = 0) :
    x = y := by
  obtain ⟨r,hr⟩ := exists_route_eq a b x y
  rw [h] at hr
  cases r with
  | via i j =>
    have h1 : access x i = 0 := by
      have h2 := access_nonneg x i
      have h3 := access_nonneg y j
      have h4 : 0 ≤ dist (port a b x i) (port a b y j) := dist_nonneg
      simp only [Route.cost] at hr
      linarith
    have h2 : access y j = 0 := by
      have ha := access_nonneg y j
      have h4 : 0 ≤ dist (port a b x i) (port a b y j) := dist_nonneg
      simp only [Route.cost] at hr
      linarith
    cases x with
    | interior e t ht htl => linarith [access_pos_interior (V:=V) e t ht htl i]
    | vertex u =>
      cases y with
      | interior e t ht htl => linarith [access_pos_interior (V:=V) e t ht htl j]
      | vertex v =>
        simpa [Route.cost,port,access] using hr
  | direct e t u ht htl hu hul =>
    simp only [Route.cost,abs_eq_zero,sub_eq_zero] at hr
    subst u
    rfl

def edgeMetric (he : ∀ e, dist (a e) (b e) ≤ len e) : MetricSpace (EdgePoint V E len) where
  dist := metricDist a b
  dist_self := metricDist_self a b
  dist_comm := metricDist_comm a b
  dist_triangle := metricDist_triangle a b he
  eq_of_dist_eq_zero := fun h => eq_of_metricDist_eq_zero a b _ _ h

theorem metricDist_vertex (u v : V) :
    metricDist a b (.vertex u : EdgePoint V E len) (.vertex v) = dist u v := by
  obtain ⟨r,hr⟩ := exists_route_eq a b (.vertex u) (.vertex v)
  cases r with
  | via i j => simpa [Route.cost,port,access] using hr.symm

end
end FarmerJohnson.CK.EdgePoint
#print axioms FarmerJohnson.CK.EdgePoint.Route.code_injective
#print axioms FarmerJohnson.CK.EdgePoint.routeValues_nonempty
#print axioms FarmerJohnson.CK.EdgePoint.routeValues_bddBelow
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_le_cost
#print axioms FarmerJohnson.CK.EdgePoint.exists_route_eq
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_nonneg
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_self
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_comm
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_triangle
#print axioms FarmerJohnson.CK.EdgePoint.eq_of_metricDist_eq_zero
#print axioms FarmerJohnson.CK.EdgePoint.edgeMetric
#print axioms FarmerJohnson.CK.EdgePoint.metricDist_vertex

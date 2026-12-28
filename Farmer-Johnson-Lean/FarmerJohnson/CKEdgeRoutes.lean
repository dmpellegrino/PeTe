import FarmerJohnson.CKWeightedVertexMetric

/-! Realization by vertices and open edges, with direct and via-port routes. -/
namespace FarmerJohnson.CK
noncomputable section

inductive EdgePoint (V E : Type*) (len : E → ℝ) where
  | vertex (v : V)
  | interior (e : E) (r : ℝ) (hr : 0 < r) (hl : r < len e)

namespace EdgePoint
variable {V E : Type*} {len : E → ℝ}
variable (a b : E → V)

def port : EdgePoint V E len → Bool → V
  | .vertex v, _ => v
  | .interior e _ _ _, false => a e
  | .interior e _ _ _, true => b e

def access : EdgePoint V E len → Bool → ℝ
  | .vertex _, _ => 0
  | .interior _ r _ _, false => r
  | .interior e r _ _, true => len e-r

theorem access_nonneg (x : EdgePoint V E len) (i : Bool) : 0 ≤ access x i := by
  cases x <;> cases i <;> simp_all [access] <;> linarith

theorem access_pos_interior (e : E) (r : ℝ) (hr : 0 < r) (hl : r < len e) (i : Bool) :
    0 < access (.interior e r hr hl : EdgePoint V E len) i := by
  cases i <;> simp [access] <;> linarith

theorem access_interior_le (e : E) (r t : ℝ) (hr : 0 < r) (hl : r < len e)
    (ht : 0 < t) (htl : t < len e) (i : Bool) :
    access (.interior e r hr hl : EdgePoint V E len) i ≤
      |r-t| + access (.interior e t ht htl : EdgePoint V E len) i := by
  cases i <;> simp only [access]
  · linarith [le_abs_self (r-t)]
  · linarith [neg_le_abs (r-t)]

theorem port_triangle [PseudoMetricSpace V] (he : ∀ e, dist (a e) (b e) ≤ len e)
    (x : EdgePoint V E len) (i j : Bool) :
    dist (port a b x i) (port a b x j) ≤ access x i + access x j := by
  cases x with
  | vertex v => simp [port,access]
  | interior e r hr hl =>
    cases i <;> cases j <;> simp [port,access]
    · linarith
    · linarith [he e]
    · rw [dist_comm]; linarith [he e]
    · linarith

inductive Route : EdgePoint V E len → EdgePoint V E len → Type _ where
  | via {x y : EdgePoint V E len} (i j : Bool) : Route x y
  | direct (e : E) (r t : ℝ) (hr : 0 < r) (hl : r < len e)
      (ht : 0 < t) (htl : t < len e) :
      Route (.interior e r hr hl) (.interior e t ht htl)

variable [PseudoMetricSpace V]

def Route.cost : {x y : EdgePoint V E len} → Route x y → ℝ
  | x, y, .via i j => access x i + dist (port a b x i) (port a b y j) + access y j
  | _, _, .direct _ r t _ _ _ _ => |r-t|

theorem Route.cost_nonneg {x y : EdgePoint V E len} (r : Route x y) :
    0 ≤ r.cost a b := by
  cases r with
  | via i j => exact add_nonneg (add_nonneg (access_nonneg x i) dist_nonneg) (access_nonneg y j)
  | direct e r t hr hl ht htl => exact abs_nonneg _

def Route.reverse {x y : EdgePoint V E len} : Route x y → Route y x
  | .via i j => .via j i
  | .direct e r t hr hl ht htl => .direct e t r ht htl hr hl

theorem Route.cost_reverse {x y : EdgePoint V E len} (r : Route x y) :
    r.reverse.cost a b = r.cost a b := by
  cases r with
  | via i j => simp only [Route.reverse,Route.cost]; rw [dist_comm]; ring
  | direct e r t hr hl ht htl => simp [Route.reverse,Route.cost,abs_sub_comm]

theorem Route.exists_comp_le (he : ∀ e, dist (a e) (b e) ≤ len e)
    {x y z : EdgePoint V E len} (r : Route x y) (s : Route y z) :
    ∃ t : Route x z, t.cost a b ≤ r.cost a b + s.cost a b := by
  cases r with
  | via i j =>
    cases s with
    | via k l =>
      refine ⟨.via i l,?_⟩
      simp only [Route.cost]
      linarith [dist_triangle (port a b x i) (port a b y j) (port a b z l),
        dist_triangle (port a b y j) (port a b y k) (port a b z l),
        port_triangle a b he y j k]
    | direct e u v hu hul hv hvl =>
      refine ⟨.via i j,?_⟩
      have h := access_interior_le (V:=V) e v u hv hvl hu hul j
      rw [abs_sub_comm v u] at h
      cases j <;> simp only [Route.cost,port] <;> linarith
  | direct e u v hu hul hv hvl =>
    cases s with
    | via i j =>
      refine ⟨.via i j,?_⟩
      have h := access_interior_le (V:=V) e u v hu hul hv hvl i
      cases i <;> simp only [Route.cost,port] <;> linarith
    | direct _ v w _ _ hw hwl =>
      refine ⟨.direct e u w hu hul hw hwl,?_⟩
      simp only [Route.cost]
      exact abs_sub_le u v w

end EdgePoint
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.EdgePoint.access_nonneg
#print axioms FarmerJohnson.CK.EdgePoint.access_pos_interior
#print axioms FarmerJohnson.CK.EdgePoint.access_interior_le
#print axioms FarmerJohnson.CK.EdgePoint.port_triangle
#print axioms FarmerJohnson.CK.EdgePoint.Route.cost_nonneg
#print axioms FarmerJohnson.CK.EdgePoint.Route.cost_reverse
#print axioms FarmerJohnson.CK.EdgePoint.Route.exists_comp_le

import FarmerJohnson.FiniteCouplings
import Mathlib.Data.ZMod.Basic

/-! The complete-graph parity fibers in the exact finite ℓ₁ testing
argument. Each edge is represented once, by its increasing endpoints,
and each cube coordinate is a bit in ZMod 2. -/
open scoped BigOperators
namespace FarmerJohnson.ParityFibers

variable (V : Type*) [Fintype V] [LinearOrder V]
abbrev Edge := {e : V × V // e.1 < e.2}
abbrev Cube := Edge V → ZMod 2

variable {V}

noncomputable def edgeBetween (x y : V) (h : x ≠ y) : Edge V :=
  if hxy : x < y then ⟨(x,y),hxy⟩
  else ⟨(y,x), lt_of_le_of_ne (le_of_not_gt hxy) (Ne.symm h)⟩

def incidence (e : Edge V) (v : V) : ZMod 2 :=
  (if v = e.val.1 then 1 else 0) + (if v = e.val.2 then 1 else 0)

def delta (x v : V) : ZMod 2 := if v = x then 1 else 0

omit [Fintype V] in
theorem edgeBetween_incidence (x y : V) (hne : x ≠ y) (v : V) :
    incidence (edgeBetween x y hne) v = delta x v + delta y v := by
  by_cases hxy : x < y
  · simp [edgeBetween,hxy,incidence,delta]
  · simp [edgeBetween,hxy,incidence,delta,add_comm]

noncomputable def boundary (u : Cube V) (v : V) : ZMod 2 :=
  ∑ e : Edge V, u e * incidence e v

def toggle (e : Edge V) (u : Cube V) : Cube V :=
  fun f => u f + if f = e then 1 else 0

theorem double_zero (a : ZMod 2) : a+a=0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul,h,zero_mul]

omit [Fintype V] in
theorem toggle_involutive (e : Edge V) (u : Cube V) :
    toggle e (toggle e u) = u := by
  funext f
  by_cases hf : f=e
  · simp only [toggle,hf,if_pos rfl,add_assoc,double_zero,add_zero]
  · simp [toggle,hf]

theorem boundary_toggle (e : Edge V) (u : Cube V) (v : V) :
    boundary (toggle e u) v = boundary u v + incidence e v := by
  classical
  unfold boundary toggle
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  simp [ite_mul]

/-- The fiber with odd-degree set {o,x}, or empty odd-degree set
when x=o. The characterization is pointwise parity mod two. -/
abbrev Fiber (o x : V) := {u : Cube V // ∀ v, boundary u v = delta o v + delta x v}

noncomputable def zeroFiber (o : V) : Fiber o o :=
  ⟨fun _ => 0, by intro v; simp [boundary,double_zero]⟩

theorem toggle_fiber {o x y : V} (e : Edge V) (he : ∀ v, incidence e v = delta x v + delta y v)
    (u : Fiber o x) : ∀ v, boundary (toggle e u.val) v = delta o v + delta y v := by
  intro v
  rw [boundary_toggle,u.property,he]
  calc
    delta o v + delta x v + (delta x v+delta y v) =
      delta o v + (delta x v+delta x v)+delta y v := by ring
    _ = _ := by rw [double_zero, add_zero]

/-- Toggling the unique edge between x and y is an exact
bijection of the corresponding parity fibers. -/
noncomputable def fiberMatch (o x y : V) (hne : x ≠ y) : Fiber o x ≃ Fiber o y where
  toFun u := ⟨toggle (edgeBetween x y hne) u.val,
    toggle_fiber _ (edgeBetween_incidence x y hne) u⟩
  invFun v := ⟨toggle (edgeBetween x y hne) v.val,
    toggle_fiber _ (fun z => (edgeBetween_incidence x y hne z).trans (add_comm _ _)) v⟩
  left_inv _ :=  Subtype.ext (toggle_involutive _ _)
  right_inv _ :=  Subtype.ext (toggle_involutive _ _)

theorem fiber_nonempty (o x : V) : Nonempty (Fiber o x) := by
  by_cases hx : o=x
  · subst x
    exact ⟨zeroFiber o⟩
  · exact ⟨fiberMatch o o x hx (zeroFiber o)⟩

noncomputable instance (o x : V) : Fintype (Fiber o x) := Fintype.ofFinite _

/-- All parity fibers have the same number of elements, and none is empty. -/
theorem fiber_card_eq (o x y : V) : Fintype.card (Fiber o x) = Fintype.card (Fiber o y) := by
  by_cases h : x=y
  · rw [h]
  · exact Fintype.card_congr (fiberMatch o x y h)

theorem fiber_card_pos (o x : V) : 0 < Fintype.card (Fiber o x) :=
  @Fintype.card_pos _ _ (fiber_nonempty o x)

section Metric
variable [PseudoMetricSpace V]

noncomputable def edgeWeight (e : Edge V) : ℝ := dist e.val.1 e.val.2

omit [Fintype V] in
theorem edgeBetween_weight (x y : V) (hne : x ≠ y) :
    edgeWeight (edgeBetween x y hne) = dist x y := by
  by_cases hxy : x < y
  · simp [edgeBetween,hxy,edgeWeight]
  · simp [edgeBetween,hxy,edgeWeight,dist_comm]

noncomputable def weightedDist (u v : Cube V) : ℝ :=
  ∑ e : Edge V, if u e = v e then 0 else edgeWeight e

theorem weightedDist_toggle (e : Edge V) (u : Cube V) :
    weightedDist u (toggle e u) = edgeWeight e := by
  classical
  unfold weightedDist
  have h : ∀ f : Edge V,
      (if u f = toggle e u f then 0 else edgeWeight f) =
        if f=e then edgeWeight f else 0 := by
    intro f
    by_cases hf : f=e
    · subst f
      have hne : u e ≠ u e + 1 := by
        intro hu
        have hz : (0:ZMod 2)=1 := add_left_cancel (by simpa only [add_zero] using hu)
        exact (by decide : (0:ZMod 2) ≠ 1) hz
      simp [toggle,hne]
    · simp [toggle,hf]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The matching has exactly the original metric displacement. -/
theorem fiberMatch_displacement (o x y : V) (hne : x ≠ y) (u : Fiber o x) :
    weightedDist u.val (fiberMatch o x y hne u).val = dist x y := by
  change weightedDist u.val (toggle (edgeBetween x y hne) u.val) = dist x y
  rw [weightedDist_toggle,edgeBetween_weight]

end Metric
end FarmerJohnson.ParityFibers

#print axioms FarmerJohnson.ParityFibers.edgeBetween_incidence
#print axioms FarmerJohnson.ParityFibers.double_zero
#print axioms FarmerJohnson.ParityFibers.toggle_involutive
#print axioms FarmerJohnson.ParityFibers.boundary_toggle
#print axioms FarmerJohnson.ParityFibers.toggle_fiber
#print axioms FarmerJohnson.ParityFibers.fiber_nonempty
#print axioms FarmerJohnson.ParityFibers.fiber_card_eq
#print axioms FarmerJohnson.ParityFibers.fiber_card_pos
#print axioms FarmerJohnson.ParityFibers.edgeBetween_weight
#print axioms FarmerJohnson.ParityFibers.weightedDist_toggle
#print axioms FarmerJohnson.ParityFibers.fiberMatch_displacement

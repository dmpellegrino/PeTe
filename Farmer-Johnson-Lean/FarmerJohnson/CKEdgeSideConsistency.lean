import FarmerJohnson.CKEdgeCone

/-! Endpoint cones plus the vertex four-point inequality make the two
endpoints of a distinct edge lie on the same side. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [MetricSpace V]

def EndpointCone (u v z : V) : Prop :=
    dist z u = dist u v + dist z v ∨ dist z v = dist u v + dist z u

theorem opposite_cones_same_edge {u v x y : V} (huv : u ≠ v)
    (hfour : dist u y + dist v x ≤ max (dist u v + dist y x) (dist u x + dist y v))
    (hx : dist v x = dist u v + dist u x)
    (hy : dist u y = dist u v + dist v y)
    (hu : EndpointCone x y u) (hv : EndpointCone x y v) :
    u = x ∧ v = y := by
  have hL : 0 < dist u v := dist_pos.mpr huv
  have hM : dist x y = dist u v + dist u x + dist v y := by
    have h1 := dist_triangle x u v
    have h2 := dist_triangle x v y
    rw [dist_comm y x,dist_comm y v] at hfour
    rcases le_max_iff.mp hfour with h | h
    · rw [dist_comm x v] at h2
      linarith
    · linarith
  have hA : dist u x = 0 := by
    rcases hu with hu|hu <;> linarith [dist_nonneg (x:=u) (y:=x),dist_nonneg (x:=v) (y:=y)]
  have hB : dist v y = 0 := by
    rcases hv with hv|hv <;> linarith [dist_nonneg (x:=u) (y:=x),dist_nonneg (x:=v) (y:=y)]
  exact ⟨dist_eq_zero.mp hA,dist_eq_zero.mp hB⟩

theorem edge_same_side {u v x y : V} (huv : u ≠ v)
    (hne : ¬(u=x ∧ v=y) ∧ ¬(u=y ∧ v=x))
    (hfour₁ : dist u y + dist v x ≤ max (dist u v + dist y x) (dist u x + dist y v))
    (hfour₂ : dist u x + dist v y ≤ max (dist u v + dist x y) (dist u y + dist x v))
    (hx : EndpointCone u v x) (hy : EndpointCone u v y)
    (hu : EndpointCone x y u) (hv : EndpointCone x y v) :
    (dist v x = dist u v + dist u x ∧ dist v y = dist u v + dist u y) ∨
    (dist u x = dist u v + dist v x ∧ dist u y = dist u v + dist v y) := by
  have hsymm (a b c : V) (h : EndpointCone a b c) : EndpointCone b a c := by
    rcases h with h|h
    · exact Or.inr (by simpa [dist_comm b a] using h)
    · exact Or.inl (by simpa [dist_comm b a] using h)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact Or.inr ⟨by simpa [dist_comm x u,dist_comm x v] using hx,
      by simpa [dist_comm y u,dist_comm y v] using hy⟩
  · exfalso
    apply hne.2
    apply opposite_cones_same_edge huv hfour₂ _ _ (hsymm x y u hu) (hsymm x y v hv)
    · simpa [dist_comm y u,dist_comm y v] using hy
    · simpa [dist_comm x u,dist_comm x v] using hx
  · exfalso
    apply hne.1
    apply opposite_cones_same_edge huv hfour₁ _ _ hu hv
    · simpa [dist_comm x u,dist_comm x v] using hx
    · simpa [dist_comm y u,dist_comm y v] using hy
  · exact Or.inl ⟨by simpa [dist_comm x u,dist_comm x v] using hx,
      by simpa [dist_comm y u,dist_comm y v] using hy⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.opposite_cones_same_edge
#print axioms FarmerJohnson.CK.edge_same_side

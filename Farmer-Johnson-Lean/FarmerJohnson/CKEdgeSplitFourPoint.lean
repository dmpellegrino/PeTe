import FarmerJohnson.CKTreeHelly
import Mathlib.Tactic

/-! A single geodesic subdivision point preserves the four-point
inequality of a vertex set if the two endpoint sides have the
usual separating-edge distance formula. -/
open Set
namespace FarmerJohnson.CK
noncomputable section

variable {G : Type*} [MetricSpace G]

def FourPointOn (s : Set G) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ w ∈ s,
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z)

theorem three_pairings_of_fourPointOn {s : Set G} (h : FourPointOn s)
    {x y z w : G} (hx : x∈s) (hy : y∈s) (hz : z∈s) (hw : w∈s) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) ∧
    dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) ∧
    dist x w + dist y z ≤ max (dist x y + dist z w) (dist x z + dist y w) := by
  refine ⟨h x hx y hy z hz w hw,?_,?_⟩
  · simpa only [dist_comm z y] using h x hx z hz y hy w hw
  · simpa only [dist_comm w z,dist_comm w y] using h x hx w hw y hy z hz

theorem edge_split_triplet_fourPoint (s : Set G) (h : FourPointOn s)
    (u v z : G) (hu : u ∈ s) (hv : v ∈ s)
    (side : G → Bool) (L t : ℝ) (ht : 0 ≤ t) (htL : t ≤ L)
    (hleft : ∀ x ∈ s, side x = false → dist z x = t + dist u x)
    (hright : ∀ x ∈ s, side x = true → dist z x = L-t + dist v x)
    (hcross : ∀ x ∈ s, ∀ y ∈ s, side x = false → side y = true →
      dist x y = dist u x + L + dist v y)
    (x y w : G) (hx : x∈s) (hy : y∈s) (hw : w∈s) :
    dist z x + dist y w ≤ max (dist z y + dist x w) (dist z w + dist x y) := by
  have hxu := dist_triangle y u w
  have hxv := dist_triangle y v w
  cases sx : side x <;> cases sy : side y <;> cases sw : side w
  · rw [hleft x hx sx,hleft y hy sy,hleft w hw sw]
    have H := h u hu x hx y hy w hw
    rcases le_total (dist u y+dist x w) (dist u w+dist x y) with H1|H1
    · rw [max_eq_right (by linarith)] at H ⊢
      linarith
    · rw [max_eq_left (by linarith)] at H ⊢
      linarith
  · rw [hleft x hx sx,hleft y hy sy,hright w hw sw,
      hcross y hy w hw sy sw,hcross x hx w hw sx sw]
    exact le_max_of_le_left (by linarith)
  · rw [hleft x hx sx,hright y hy sy,hleft w hw sw,
      dist_comm y w,hcross w hw y hy sw sy,hcross x hx y hy sx sy]
    exact le_max_of_le_right (by linarith)
  · rw [hleft x hx sx,hright y hy sy,hright w hw sw,
      hcross x hx w hw sx sw,hcross x hx y hy sx sy]
    apply le_max_of_le_left
    linarith [dist_comm y v]
  · rw [hright x hx sx,hleft y hy sy,hleft w hw sw,
      dist_comm x y,dist_comm x w,hcross y hy x hx sy sx,hcross w hw x hx sw sx]
    apply le_max_of_le_left
    linarith [dist_comm y u]
  · rw [hright x hx sx,hleft y hy sy,hright w hw sw,
      hcross y hy w hw sy sw,dist_comm x y,hcross y hy x hx sy sx]
    exact le_max_of_le_right (by linarith)
  · rw [hright x hx sx,hright y hy sy,hleft w hw sw,
      dist_comm y w,dist_comm x w,hcross w hw y hy sw sy,hcross w hw x hx sw sx]
    exact le_max_of_le_left (by linarith)
  · rw [hright x hx sx,hright y hy sy,hright w hw sw]
    have H := h v hv x hx y hy w hw
    rcases le_total (dist v y+dist x w) (dist v w+dist x y) with H1|H1
    · rw [max_eq_right (by linarith)] at H ⊢
      linarith
    · rw [max_eq_left (by linarith)] at H ⊢
      linarith

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.three_pairings_of_fourPointOn
#print axioms FarmerJohnson.CK.edge_split_triplet_fourPoint

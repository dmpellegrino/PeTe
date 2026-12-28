import FarmerJohnson.CKEdgeSplitFourPoint

/-! The maximum-of-endpoint-distances formula preserves the four-point
inequality under insertion. Unlike the minimum route formula, this
maximum formula needs no case distinction on the old points. -/
open Set
namespace FarmerJohnson.CK
noncomputable section
variable {G : Type*} [MetricSpace G]

theorem fourPoint_duplicate (x y z w : G)
    (h : x=y ∨ x=z ∨ x=w ∨ y=z ∨ y=w ∨ z=w) :
    dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) := by
  rcases h with h|h|h|h|h|h
  · subst y
    apply le_max_of_le_left
    rw [dist_self,zero_add]
    linarith [dist_triangle z x w,dist_comm z x]
  · subst z
    apply le_max_of_le_right
    linarith [dist_comm y x]
  · subst w
    apply le_max_of_le_left
    linarith [dist_comm z x,dist_comm y x]
  · subst z
    exact le_max_of_le_left le_rfl
  · subst w
    apply le_max_of_le_right
    linarith [dist_comm z y]
  · subst w
    apply le_max_of_le_left
    rw [dist_self,add_zero]
    linarith [dist_triangle x z y,dist_comm z y]

theorem max_insert_triplet_fourPoint {s : Set G} (h : FourPointOn s)
    (u v p : G) (hu : u∈s) (hv : v∈s) (a b : ℝ)
    (hmax : ∀ x∈s, dist p x = max (dist u x-a) (dist v x-b))
    (x y w : G) (hx : x∈s) (hy : y∈s) (hw : w∈s) :
    dist p x + dist y w ≤ max (dist p y+dist x w) (dist p w+dist x y) := by
  have hyu : dist u y-a ≤ dist p y := by rw [hmax y hy]; exact le_max_left _ _
  have hyv : dist v y-b ≤ dist p y := by rw [hmax y hy]; exact le_max_right _ _
  have hwu : dist u w-a ≤ dist p w := by rw [hmax w hw]; exact le_max_left _ _
  have hwv : dist v w-b ≤ dist p w := by rw [hmax w hw]; exact le_max_right _ _
  have Hu : dist u x-a + dist y w ≤ max (dist p y+dist x w) (dist p w+dist x y) := by
    have H := h u hu x hx y hy w hw
    rcases le_total (dist u y+dist x w) (dist u w+dist x y) with H1|H1
    · rw [max_eq_right H1] at H
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left H1] at H
      exact le_max_of_le_left (by linarith)
  have Hv : dist v x-b + dist y w ≤ max (dist p y+dist x w) (dist p w+dist x y) := by
    have H := h v hv x hx y hy w hw
    rcases le_total (dist v y+dist x w) (dist v w+dist x y) with H1|H1
    · rw [max_eq_right H1] at H
      exact le_max_of_le_right (by linarith)
    · rw [max_eq_left H1] at H
      exact le_max_of_le_left (by linarith)
  rw [hmax x hx]
  rcases le_total (dist u x-a) (dist v x-b) with H|H
  · rwa [max_eq_right H]
  · rwa [max_eq_left H]

theorem fourPoint_insert_max {s : Set G} (h : FourPointOn s)
    (u v p : G) (hu : u∈s) (hv : v∈s) (a b : ℝ)
    (hmax : ∀ x∈s, dist p x = max (dist u x-a) (dist v x-b)) :
    FourPointOn (insert p s) := by
  let H := max_insert_triplet_fourPoint h u v p hu hv a b hmax
  intro x hx y hy z hz w hw
  simp only [mem_insert_iff] at hx hy hz hw
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rcases hz with hz|hz <;> rcases hw with hw|hw
  all_goals try subst x
  all_goals try subst y
  all_goals try subst z
  all_goals try subst w
  all_goals first | (apply fourPoint_duplicate; tauto) | skip
  · exact H y z w hy hz hw
  · simpa only [dist_comm,add_comm,max_comm] using H x z w hx hz hw
  · simpa only [dist_comm,add_comm,max_comm] using H w x y hw hx hy
  · simpa only [dist_comm,add_comm,max_comm] using H z x y hz hx hy
  · exact h x hx y hy z hz w hw

/-- If every additional point has a maximum formula in terms of two
original points, applicable against any other point of the enlarged
set, then the enlarged metric inherits four-point. -/
theorem fourPoint_extend_finite_max (s S : Set G) (h : FourPointOn s) (hs : s⊆S)
    (hmax : ∀ p∈S, p∉s → ∃ u∈s, ∃ v∈s, ∃ a b : ℝ,
      ∀ x∈S, x≠p → dist p x = max (dist u x-a) (dist v x-b))
    (A : Finset G) (hA : ∀ p∈A, p∈S) :
    FourPointOn (s∪↑A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using h
  | @insert p A hp ih =>
    have hpS := hA p (Finset.mem_insert_self _ _)
    have hAS : ∀ x∈A, x∈S := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have H := ih hAS
    have hset : s ∪ (↑(insert p A) : Set G) = insert p (s ∪ ↑A) := by
      ext x
      simp only [mem_union,Finset.coe_insert,mem_insert_iff,Finset.mem_coe]
      tauto
    rw [hset]
    by_cases hps : p∈s
    · have Hmem : p ∈ s∪(↑A : Set G) := Or.inl hps
      rw [insert_eq_of_mem Hmem]
      exact H
    · obtain ⟨u,hu,v,hv,a,b,hformula⟩ := hmax p hpS hps
      apply fourPoint_insert_max H u v p (Or.inl hu) (Or.inl hv) a b
      intro x hx
      have hxS : x∈S := hx.elim (hs ·) (hAS x ·)
      have hxp : x≠p := by
        intro hxp
        subst x
        exact hx.elim hps hp
      exact hformula x hxS hxp

/-- The extended four-point inequality only uses four marked points,
so no finiteness assumption on the enlarged set is needed. -/
theorem fourPoint_extend_max (s S : Set G) (h : FourPointOn s) (hs : s⊆S)
    (hmax : ∀ p∈S, p∉s → ∃ u∈s, ∃ v∈s, ∃ a b : ℝ,
      ∀ x∈S, x≠p → dist p x = max (dist u x-a) (dist v x-b)) :
    FourPointOn S := by
  classical
  intro x hx y hy z hz w hw
  let A : Finset G := {x,y,z,w}
  have hA : ∀ p∈A, p∈S := by
    intro p hp
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have H := fourPoint_extend_finite_max s S h hs hmax A hA
  exact H x (Or.inr (by simp [A])) y (Or.inr (by simp [A]))
    z (Or.inr (by simp [A])) w (Or.inr (by simp [A]))

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.fourPoint_duplicate
#print axioms FarmerJohnson.CK.max_insert_triplet_fourPoint
#print axioms FarmerJohnson.CK.fourPoint_insert_max
#print axioms FarmerJohnson.CK.fourPoint_extend_finite_max
#print axioms FarmerJohnson.CK.fourPoint_extend_max

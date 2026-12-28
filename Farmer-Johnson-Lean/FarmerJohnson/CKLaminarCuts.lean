import FarmerJohnson.CKCompatibleCutMetric

/-! Laminar families (nested or disjoint supports) give compatible
binary cuts and hence four-point metrics. -/
open Set
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {V I : Type*}

def cutSupport (f : V → Bool) : Set V := {v | f v = true}

theorem compatibleCuts_of_laminar (f g : V → Bool)
    (hl : cutSupport f ⊆ cutSupport g ∨ cutSupport g ⊆ cutSupport f ∨
      Disjoint (cutSupport f) (cutSupport g)) :
    CompatibleCuts f g := by
  rintro ⟨x00,x01,x10,x11,h00,h01,h10,h11⟩
  rcases hl with h|h|h
  · have hg : g x10 = true := h h10.1
    simp [h10.2] at hg
  · have hf : f x01 = true := h h01.2
    simp [h01.1] at hf
  · exact Set.disjoint_left.mp h h11.1 h11.2

theorem weighted_laminar_cut_fourPoint [Fintype I]
    (f : I → V → Bool) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i j, cutSupport (f i) ⊆ cutSupport (f j) ∨
      cutSupport (f j) ⊆ cutSupport (f i) ∨ Disjoint (cutSupport (f i)) (cutSupport (f j)))
    (x y z w : V) :
    weightedCutDistance f a x y + weightedCutDistance f a z w ≤
      max (weightedCutDistance f a x z + weightedCutDistance f a y w)
        (weightedCutDistance f a x w + weightedCutDistance f a y z) :=
  weighted_compatible_cut_fourPoint f a ha
    (fun i j => compatibleCuts_of_laminar (f i) (f j) (hl i j)) x y z w

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.compatibleCuts_of_laminar
#print axioms FarmerJohnson.CK.weighted_laminar_cut_fourPoint

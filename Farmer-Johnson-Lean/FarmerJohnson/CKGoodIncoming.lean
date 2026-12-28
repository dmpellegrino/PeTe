import FarmerJohnson.CKGoodSwitch
import FarmerJohnson.CKIncomingSwitch
import FarmerJohnson.CKSwitchLabels
namespace FarmerJohnson.CK
noncomputable section
attribute [local instance] Classical.propDecidable
variable {S : Type*} [Fintype S] {n m : ℕ}

theorem admissible_incoming (y : GoodLift S n m) :
    (Finset.univ.filter (fun p : GoodLift S n m × SwapTag S n =>
      admissibleTag p.1 p.2 ∧ swapGood p.1 p.2 = y)).card ≤
      Fintype.card (Slot S n)*Fintype.card (LiftBase S)^(m+1) := by
  classical
  refine le_trans ?_ (incomingLabels_card_le y.val (m+1))
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨x,q,j⟩ hp
    obtain ⟨hv,hxy⟩ := (Finset.mem_filter.mp hp).2
    change swapGood x (q,j) = y at hxy
    subst y
    change (q,j) ∈ incomingLabels (swapGood x (q,j)).val (m+1)
    rw [swapGood_val _ _ hv]
    apply incoming_label_of_bad_far x.val (m+1) q j (farAuxIndices_ne _ _ _ _ _ hv.2) hv.1
    intro u v hu hw p
    exact (auxFar_of_not_near x.val q.1 q.2 j (m+1) (Finset.mem_sdiff.mp hv.2).2 u v hu hw p).le
  · rintro ⟨x,l⟩ hx ⟨z,r⟩ hz h
    change l = r at h
    subst r
    obtain ⟨hv,hx'⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hw,hz'⟩ := (Finset.mem_filter.mp hz).2
    have he : swapGood x l = swapGood z l := hx'.trans hz'.symm
    have he' := congrArg Subtype.val he
    rw [swapGood_val _ _ hv,swapGood_val _ _ hw] at he'
    have H := congrArg (fun ξ => swapRaw ξ l) he'
    simp only [swapRaw,switchAssignment_involution] at H
    exact Prod.ext (Subtype.ext H) rfl
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.admissible_incoming

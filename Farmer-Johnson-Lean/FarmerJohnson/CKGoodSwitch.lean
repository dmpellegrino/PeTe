import FarmerJohnson.CKRetainFar
import FarmerJohnson.CKFarAuxChoices
namespace FarmerJohnson.CK
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev GoodLift (S : Type*) [Fintype S] (n m : ℕ) := {ξ : LiftAssignments S n // highGirthEvent S n m ξ}
abbrev SwapTag (S : Type*) [Fintype S] (n : ℕ) := Slot S n × Fin n
variable {S : Type*} [Fintype S] {n m : ℕ}
def swapRaw (ξ : LiftAssignments S n) (l : SwapTag S n) :=
  switchAssignment ξ l.1.1 l.1.2 l.2
def admissibleTag (x : GoodLift S n m) (l : SwapTag S n) : Prop :=
  l.1 ∈ badSlots x.val (m+1) ∧ l.2 ∈ farAuxIndices x.val l.1.1 l.1.2 (m+1)
def levelBad (x : GoodLift S n m) := (badSlots x.val (m+1)).card

theorem admissible_retain (x : GoodLift S n m) (l : SwapTag S n) (hl : admissibleTag x l) :
    RetainsCycles x.val l.1.1 l.1.2 l.2 (m+1) := by
  apply retain_far _ _ _ _ (farAuxIndices_ne _ _ _ _ _ hl.2) _ (next_girth m x.property)
  intro u v hu hv p
  exact (auxFar_of_not_near x.val l.1.1 l.1.2 l.2 (m+1)
    (Finset.mem_sdiff.mp hl.2).2 u v hu hv p).le

def swapGood (x : GoodLift S n m) (l : SwapTag S n) : GoodLift S n m :=
  if h : admissibleTag x l then
    ⟨swapRaw x.val l,retained_girth _ _ _ _ m (admissible_retain x l h) x.property⟩
  else x

theorem swapGood_val (x : GoodLift S n m) (l : SwapTag S n) (hl : admissibleTag x l) :
    (swapGood x l).val = swapRaw x.val l := by rw [swapGood,dif_pos hl]

theorem swapGood_decreases (x : GoodLift S n m) (l : SwapTag S n) (hl : admissibleTag x l) :
    levelBad (swapGood x l) < levelBad x := by
  unfold levelBad
  rw [swapGood_val x l hl]
  exact badSlots_decrease _ _ _ _ _ (farAuxIndices_ne _ _ _ _ _ hl.2) (admissible_retain x l hl) hl.1

theorem admissible_count (x : GoodLift S n m) :
    levelBad x * (n - 4*Fintype.card (LiftBase S)^(m+1)) ≤
    (Finset.univ.filter (admissibleTag x)).card := by
  classical
  let B := badSlots x.val (m+1)
  let F (q : Slot S n) := farAuxIndices x.val q.1 q.2 (m+1)
  let T := B.sigma F
  let f : (Σ _q : Slot S n, Fin n) → SwapTag S n := fun z => (z.1,z.2)
  have hi : Function.Injective f := by rintro ⟨q,j⟩ ⟨r,k⟩ h; simp [f] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  have hs : T.image f ⊆ Finset.univ.filter (admissibleTag x) := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_sigma.mp hz⟩
  refine le_trans ?_ (Finset.card_le_card hs)
  rw [Finset.card_image_of_injective _ hi,Finset.card_sigma]
  exact (show levelBad x * _ = ∑ _q ∈ B, (n - 4*Fintype.card (LiftBase S)^(m+1)) by
    rw [Finset.sum_const,smul_eq_mul]; rfl).trans_le
    (Finset.sum_le_sum fun q _ => farAuxIndices_card_lower x.val q.1 q.2 (m+1))
end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.admissible_retain
#print axioms FarmerJohnson.CK.swapGood_val
#print axioms FarmerJohnson.CK.swapGood_decreases
#print axioms FarmerJohnson.CK.admissible_count

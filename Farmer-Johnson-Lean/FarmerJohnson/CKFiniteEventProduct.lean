import FarmerJohnson.CKLiftExistenceReduction
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Prod

/-! Exact uniform product and coordinate marginal laws in the finite
probability space used for random lifts. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

theorem finiteEventMass_equiv (e : A ≃ B) (P : B → Prop) :
    finiteEventMass (fun a => P (e a)) = finiteEventMass P := by
  classical
  unfold finiteEventMass
  rw [Fintype.card_congr e]
  congr 1
  have h := Fintype.card_congr (e.subtypeEquivOfSubtype (p:=P)).symm
  rw [Fintype.card_of_subtype (Finset.univ.filter P) (by simp),
    Fintype.card_of_subtype (Finset.univ.filter (fun a => P (e a))) (by simp)] at h
  exact_mod_cast h.symm

theorem finiteEventMass_congr (P Q : A → Prop) (h : ∀ a, P a ↔ Q a) :
    finiteEventMass P = finiteEventMass Q := by
  have he : P = Q := funext (fun a => propext (h a))
  rw [he]

theorem finiteEventMass_true [Nonempty A] :
    finiteEventMass (fun _ : A => True) = 1 := by
  classical
  unfold finiteEventMass
  have hf : @Finset.filter A (fun _ => True) (fun _ => Classical.propDecidable _) Finset.univ = Finset.univ :=
    by ext x; simp
  rw [hf,Finset.card_univ]
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self h

theorem finiteEventMass_prod (P : A → Prop) (Q : B → Prop) :
    finiteEventMass (fun z : A × B => P z.1 ∧ Q z.2) =
      finiteEventMass P * finiteEventMass Q := by
  classical
  unfold finiteEventMass
  have he : @Finset.filter (A × B) (fun z => P z.1 ∧ Q z.2)
      (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by ext z; simp
  rw [he,Finset.card_product,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

theorem finiteEventMass_fst [Nonempty B] (P : A → Prop) :
    finiteEventMass (fun z : A × B => P z.1) = finiteEventMass P := by
  have he := finiteEventMass_prod P (fun _ : B => True)
  simpa only [and_true,finiteEventMass_true,mul_one] using he

theorem finiteEventMass_snd [Nonempty A] (Q : B → Prop) :
    finiteEventMass (fun z : A × B => Q z.2) = finiteEventMass Q := by
  have he := finiteEventMass_prod (fun _ : A => True) Q
  simpa only [true_and,finiteEventMass_true,one_mul] using he

variable {I : Type*} [Fintype I] [DecidableEq I] (r : I → Prop) [DecidablePred r]
variable {V : Type*} [Fintype V] [Nonempty V]

theorem finiteEventMass_restrict_coordinates (P : ({i : I // r i} → V) → Prop) :
    finiteEventMass (fun f : I → V => P (fun i => f i.val)) = finiteEventMass P := by
  classical
  let e := Equiv.piEquivPiSubtypeProd r (fun _ => V)
  have he := finiteEventMass_equiv e (fun z => P z.1)
  change finiteEventMass (fun f : I → V => P (fun i => f i.val)) =
    finiteEventMass (fun z : ({i : I // r i} → V) × ({i : I // ¬ r i} → V) => P z.1) at he
  rw [finiteEventMass_fst] at he
  exact he

omit [Nonempty V] in
theorem finiteEventMass_complementary_coordinates (P : ({i : I // r i} → V) → Prop)
    (Q : ({i : I // ¬ r i} → V) → Prop) :
    finiteEventMass (fun f : I → V => P (fun i => f i.val) ∧ Q (fun i => f i.val)) =
      finiteEventMass P * finiteEventMass Q := by
  classical
  let e := Equiv.piEquivPiSubtypeProd r (fun _ => V)
  exact (finiteEventMass_equiv e (fun z => P z.1 ∧ Q z.2)).trans (finiteEventMass_prod P Q)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_equiv
#print axioms FarmerJohnson.CK.finiteEventMass_congr
#print axioms FarmerJohnson.CK.finiteEventMass_true
#print axioms FarmerJohnson.CK.finiteEventMass_prod
#print axioms FarmerJohnson.CK.finiteEventMass_fst
#print axioms FarmerJohnson.CK.finiteEventMass_snd
#print axioms FarmerJohnson.CK.finiteEventMass_restrict_coordinates
#print axioms FarmerJohnson.CK.finiteEventMass_complementary_coordinates

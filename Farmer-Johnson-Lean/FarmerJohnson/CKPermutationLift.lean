import FarmerJohnson.CKEdgeExpansion
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Finite permutation lifts of K_S □ K₄. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} (n : ℕ)

abbrev LiftBase (S : Type*) := S × Fin 4
abbrev LiftFiber (n : ℕ) := Fin 4 × Fin n
abbrev LiftVertex (S : Type*) (n : ℕ) := S × LiftFiber n

def baseAdj (a b : LiftBase S) : Prop :=
  (a.1 = b.1 ∧ a.2 ≠ b.2) ∨ (a.1 ≠ b.1 ∧ a.2 = b.2)

theorem baseAdj_symm {a b : LiftBase S} (h : baseAdj a b) : baseAdj b a := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨h1.symm,Ne.symm h2⟩
  · exact Or.inr ⟨Ne.symm h1,h2.symm⟩

theorem baseAdj_irrefl (a : LiftBase S) : ¬ baseAdj a a := by simp [baseAdj]

structure PermutationLift (S : Type*) (n : ℕ) where
  perm : LiftBase S → LiftBase S → Equiv.Perm (Fin n)
  inverse : ∀ a b, baseAdj a b → perm b a = (perm a b).symm

def liftAdj (P : PermutationLift S n) (a b : LiftVertex S n) : Prop :=
  baseAdj (a.1,a.2.1) (b.1,b.2.1) ∧
    P.perm (a.1,a.2.1) (b.1,b.2.1) a.2.2 = b.2.2

theorem liftAdj_symm (P : PermutationLift S n) {a b : LiftVertex S n}
    (h : liftAdj n P a b) : liftAdj n P b a := by
  refine ⟨baseAdj_symm h.1,?_⟩
  rw [P.inverse _ _ h.1,← h.2]
  exact Equiv.symm_apply_apply _ _

theorem liftAdj_irrefl (P : PermutationLift S n) (a : LiftVertex S n) :
    ¬ liftAdj n P a a := fun h => baseAdj_irrefl _ h.1

def liftGraph (P : PermutationLift S n) : SimpleGraph (LiftVertex S n) where
  Adj := liftAdj n P
  symm := fun _ _ => liftAdj_symm n P
  loopless := liftAdj_irrefl n P

def horizontalMatching (P : PermutationLift S n) (x y : S) : LiftFiber n ≃ LiftFiber n where
  toFun a := (a.1, P.perm (x,a.1) (y,a.1) a.2)
  invFun b := (b.1, (P.perm (x,b.1) (y,b.1)).symm b.2)
  left_inv a := by simp
  right_inv a := by simp

theorem matching_is_edge (P : PermutationLift S n) (x y : S) (hxy : x ≠ y)
    (a : LiftFiber n) : liftAdj n P (x,a) (y,horizontalMatching n P x y a) := by
  exact ⟨Or.inr ⟨hxy,rfl⟩,rfl⟩

def verticalAdj (P : PermutationLift S n) (x : S) (a b : LiftFiber n) : Prop :=
  a.1 ≠ b.1 ∧ P.perm (x,a.1) (x,b.1) a.2 = b.2

theorem verticalAdj_iff_lift (P : PermutationLift S n) (x : S) (a b : LiftFiber n) :
    verticalAdj n P x a b ↔ liftAdj n P (x,a) (x,b) := by
  simp [verticalAdj,liftAdj,baseAdj]

theorem verticalAdj_symm (P : PermutationLift S n) (x : S) {a b : LiftFiber n}
    (h : verticalAdj n P x a b) : verticalAdj n P x b a :=
  (verticalAdj_iff_lift n P x b a).mpr
    (liftAdj_symm n P ((verticalAdj_iff_lift n P x a b).mp h))

theorem vertical_degree (P : PermutationLift S n) (x : S) (a : LiftFiber n) :
    degree (verticalAdj n P x) a = 3 := by
  classical
  let B := Finset.univ.filter fun k : Fin 4 => a.1 ≠ k
  let f (k : Fin 4) : LiftFiber n := (k,P.perm (x,a.1) (x,k) a.2)
  have hinj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have he : Finset.univ.filter (verticalAdj n P x a) = B.image f := by
    ext b
    constructor
    · intro hb
      have h := (Finset.mem_filter.mp hb).2
      refine Finset.mem_image.mpr ⟨b.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,?_⟩
      exact Prod.ext rfl h.2
    · rintro hb
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2,rfl⟩
  unfold degree
  rw [he, Finset.card_image_of_injective _ hinj]
  have hb : B = Finset.univ.erase a.1 := by
    ext k
    simp [B,ne_comm]
  rw [hb,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  decide

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.baseAdj_symm
#print axioms FarmerJohnson.CK.baseAdj_irrefl
#print axioms FarmerJohnson.CK.liftAdj_symm
#print axioms FarmerJohnson.CK.liftAdj_irrefl
#print axioms FarmerJohnson.CK.matching_is_edge
#print axioms FarmerJohnson.CK.verticalAdj_iff_lift
#print axioms FarmerJohnson.CK.verticalAdj_symm
#print axioms FarmerJohnson.CK.vertical_degree

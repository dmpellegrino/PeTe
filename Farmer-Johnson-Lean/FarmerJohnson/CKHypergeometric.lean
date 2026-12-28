import FarmerJohnson.CKVerticalLaw
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma

/-! Exact finite hypergeometric law for the image of a fixed subset under
a uniformly sampled permutation. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

variable {U : Type*} [Fintype U]

theorem finiteEventMass_card_subtype (P : U → Prop) [Fintype {u : U // P u}] :
    finiteEventMass P = (Fintype.card {u : U // P u} : ℝ) / Fintype.card U := by
  classical
  unfold finiteEventMass
  rw [Fintype.card_of_subtype (@Finset.filter U P (fun _ => Classical.propDecidable _) Finset.univ)
    (by intro u; simp)]

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_perm_map_of_card_eq (A B : Finset α) (h : A.card = B.card) :
    ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = B := by
  let e := Finset.equivOfCardEq h
  let σ : Equiv.Perm α := e.extendSubtype
  refine ⟨σ,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
    exact e.extendSubtype_mem a ha
  · rw [Finset.card_map,h]

def permImageFiberEquiv (A T : Finset α) (h : A.card = T.card) :
    {σ : Equiv.Perm α // A.map σ.toEmbedding = A} ≃
      {σ : Equiv.Perm α // A.map σ.toEmbedding = T} := by
  classical
  let τ := Classical.choose (exists_perm_map_of_card_eq A T h)
  have hτ : A.map τ.toEmbedding = T := Classical.choose_spec (exists_perm_map_of_card_eq A T h)
  let e : Equiv.Perm α ≃ Equiv.Perm α :=
    { toFun := fun σ => σ.trans τ
      invFun := fun σ => σ.trans τ.symm
      left_inv := by intro σ; ext a; simp
      right_inv := by intro σ; ext a; simp }
  apply e.subtypeEquiv
  intro σ
  have he : A.map (e σ).toEmbedding = (A.map σ.toEmbedding).map τ.toEmbedding := by
    rw [Finset.map_map]
    rfl
  rw [he,← hτ]
  exact ⟨fun hEq => by rw [hEq],fun hEq => Finset.map_injective _ hEq⟩

def permInclusionSigmaEquiv (A B : Finset α) :
    {σ : Equiv.Perm α // A.map σ.toEmbedding ⊆ B} ≃
      Σ T : ↥(B.powersetCard A.card), {σ : Equiv.Perm α // A.map σ.toEmbedding = T.val} where
  toFun σ := ⟨⟨A.map σ.val.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨σ.property,Finset.card_map _⟩⟩,σ.val,rfl⟩
  invFun z := ⟨z.2.val,by rw [z.2.property]; exact (Finset.mem_powersetCard.mp z.1.property).1⟩
  left_inv σ := by ext; rfl
  right_inv := by
    rintro ⟨⟨T,hT⟩,⟨σ,hσ⟩⟩
    change A.map σ.toEmbedding = T at hσ
    subst T
    rfl

def permInclusionProdEquiv (A B : Finset α) :
    {σ : Equiv.Perm α // A.map σ.toEmbedding ⊆ B} ≃
      ↥(B.powersetCard A.card) × {σ : Equiv.Perm α // A.map σ.toEmbedding = A} :=
  (permInclusionSigmaEquiv A B).trans
    (Equiv.sigmaEquivProdOfEquiv fun T =>
      (permImageFiberEquiv A T.val (Finset.mem_powersetCard.mp T.property).2.symm).symm)

def permImageStabilizerCard (A : Finset α) : ℕ :=
  Fintype.card {σ : Equiv.Perm α // A.map σ.toEmbedding = A}

theorem perm_image_stabilizer_card_pos (A : Finset α) : 0 < permImageStabilizerCard A := by
  unfold permImageStabilizerCard
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨Equiv.refl _,by simp⟩⟩

theorem card_perm_inclusion (A B : Finset α) :
    Fintype.card {σ : Equiv.Perm α // A.map σ.toEmbedding ⊆ B} =
      B.card.choose A.card * permImageStabilizerCard A := by
  rw [Fintype.card_congr (permInclusionProdEquiv A B),Fintype.card_prod,Fintype.card_coe,
    Finset.card_powersetCard,permImageStabilizerCard]

theorem card_perm_total (A : Finset α) :
    Fintype.card (Equiv.Perm α) =
      (Fintype.card α).choose A.card * permImageStabilizerCard A := by
  have h := card_perm_inclusion A Finset.univ
  rw [Finset.card_univ] at h
  have he : {σ : Equiv.Perm α // A.map σ.toEmbedding ⊆ Finset.univ} ≃ Equiv.Perm α :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.subset_univ _)
  exact (Fintype.card_congr he).symm.trans h

theorem permutation_subset_mass (A B : Finset α) :
    finiteEventMass (fun σ : Equiv.Perm α => A.map σ.toEmbedding ⊆ B) =
      (B.card.choose A.card : ℝ) / (Fintype.card α).choose A.card := by
  classical
  rw [finiteEventMass_card_subtype,card_perm_inclusion,card_perm_total A,Nat.cast_mul,Nat.cast_mul]
  have h : (permImageStabilizerCard A : ℝ) ≠ 0 := by
    exact_mod_cast (perm_image_stabilizer_card_pos A).ne'
  exact mul_div_mul_right _ _ h

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_card_subtype
#print axioms FarmerJohnson.CK.exists_perm_map_of_card_eq
#print axioms FarmerJohnson.CK.perm_image_stabilizer_card_pos
#print axioms FarmerJohnson.CK.card_perm_inclusion
#print axioms FarmerJohnson.CK.card_perm_total
#print axioms FarmerJohnson.CK.permutation_subset_mass

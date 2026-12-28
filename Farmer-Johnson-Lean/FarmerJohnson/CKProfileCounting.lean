import FarmerJohnson.CKExpansionProfiles

/-! Exact counting of pairs A ⊆ B with prescribed sizes on the four
slices, reducing the expansion bound to polynomially many profiles. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

variable {n : ℕ}

def joinLiftSlices (g : Fin 4 → Finset (Fin n)) : Finset (LiftFiber n) :=
  Finset.univ.biUnion (fun i => (g i).map ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩)

theorem mem_joinLiftSlices (g : Fin 4 → Finset (Fin n)) (i : Fin 4) (j : Fin n) :
    (i,j) ∈ joinLiftSlices g ↔ j ∈ g i := by
  unfold joinLiftSlices
  simp [Prod.ext_iff]

theorem liftSlice_joinLiftSlices (g : Fin 4 → Finset (Fin n)) (i : Fin 4) :
    liftSlice (joinLiftSlices g) i = g i := by
  ext j
  rw [mem_liftSlice,mem_joinLiftSlices]

theorem joinLiftSlices_liftSlice (A : Finset (LiftFiber n)) :
    joinLiftSlices (liftSlice A) = A := by
  ext ⟨i,j⟩
  rw [mem_joinLiftSlices,mem_liftSlice]

theorem joinLiftSlices_mono {g h : Fin 4 → Finset (Fin n)} (H : ∀ i, g i ⊆ h i) :
    joinLiftSlices g ⊆ joinLiftSlices h := by
  intro ⟨i,j⟩ hj
  exact (mem_joinLiftSlices h i j).mpr (H i ((mem_joinLiftSlices g i j).mp hj))

def NestedLiftPair (n : ℕ) :=
  {z : Finset (LiftFiber n) × Finset (LiftFiber n) // z.1 ⊆ z.2}

instance : Fintype (NestedLiftPair n) := by
  classical
  unfold NestedLiftPair
  infer_instance

abbrev LiftProfile (n : ℕ) := Fin 4 → Fin (n+1) × Fin (n+1)

def sliceCountFin (A : Finset (LiftFiber n)) (i : Fin 4) : Fin (n+1) :=
  ⟨(liftSlice A i).card,Nat.lt_succ_of_le (by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (liftSlice A i))⟩

def liftProfile (z : NestedLiftPair n) : LiftProfile n :=
  fun i => (sliceCountFin z.val.1 i,sliceCountFin z.val.2 i)

def NestedSlice (n a b : ℕ) :=
  {z : Finset (Fin n) × Finset (Fin n) // z.1 ⊆ z.2 ∧ z.1.card = a ∧ z.2.card = b}

instance (a b : ℕ) : Fintype (NestedSlice n a b) := by
  classical
  unfold NestedSlice
  infer_instance

def nestedSliceEquiv (n a b : ℕ) :
    NestedSlice n a b ≃ Σ B : ↥((Finset.univ : Finset (Fin n)).powersetCard b),
      ↥(B.val.powersetCard a) where
  toFun z := ⟨⟨z.val.2,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,z.property.2.2⟩⟩,
    ⟨z.val.1,Finset.mem_powersetCard.mpr ⟨z.property.1,z.property.2.1⟩⟩⟩
  invFun z := ⟨(z.2.val,z.1.val), (Finset.mem_powersetCard.mp z.2.property).1,
    (Finset.mem_powersetCard.mp z.2.property).2,(Finset.mem_powersetCard.mp z.1.property).2⟩
  left_inv z := by rfl
  right_inv z := by rfl

theorem nestedSlice_card (n a b : ℕ) :
    Fintype.card (NestedSlice n a b) = n.choose b * b.choose a := by
  rw [Fintype.card_congr (nestedSliceEquiv n a b),Fintype.card_sigma]
  simp only [Fintype.card_coe,Finset.card_powersetCard,
    (show ∀ B : ↥((Finset.univ : Finset (Fin n)).powersetCard b), B.val.card=b from
      fun B => (Finset.mem_powersetCard.mp B.property).2),
    Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  rfl

def assembleProfile {p : LiftProfile n}
    (f : ∀ i, NestedSlice n (p i).1.val (p i).2.val) : NestedLiftPair n :=
  ⟨(joinLiftSlices (fun i => (f i).val.1),joinLiftSlices (fun i => (f i).val.2)),
    joinLiftSlices_mono (fun i => (f i).property.1)⟩

theorem liftProfile_assembleProfile (p : LiftProfile n)
    (f : ∀ i, NestedSlice n (p i).1.val (p i).2.val) :
    liftProfile (assembleProfile f) = p := by
  funext i
  apply Prod.ext <;> apply Fin.ext
  · simp only [liftProfile,sliceCountFin,assembleProfile,liftSlice_joinLiftSlices]
    exact (f i).property.2.1
  · simp only [liftProfile,sliceCountFin,assembleProfile,liftSlice_joinLiftSlices]
    exact (f i).property.2.2

def liftProfileFiberEquiv (p : LiftProfile n) :
    {z : NestedLiftPair n // liftProfile z = p} ≃
    ∀ i, NestedSlice n (p i).1.val (p i).2.val where
  toFun z i := ⟨(liftSlice z.val.val.1 i,liftSlice z.val.val.2 i),
    liftSlice_subset z.val.property i,
    congrArg (fun q : LiftProfile n => (q i).1.val) z.property,
    congrArg (fun q : LiftProfile n => (q i).2.val) z.property⟩
  invFun f := ⟨assembleProfile f,liftProfile_assembleProfile p f⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> exact joinLiftSlices_liftSlice _
  right_inv f := by
    funext i
    apply Subtype.ext
    apply Prod.ext <;> exact liftSlice_joinLiftSlices _ _

theorem liftProfile_fiber_card (p : LiftProfile n) :
    Fintype.card {z : NestedLiftPair n // liftProfile z = p} =
      ∏ i : Fin 4, n.choose (p i).2.val * (p i).2.val.choose (p i).1.val := by
  classical
  rw [Fintype.card_congr (liftProfileFiberEquiv p),Fintype.card_pi]
  simp_rw [nestedSlice_card]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.mem_joinLiftSlices
#print axioms FarmerJohnson.CK.liftSlice_joinLiftSlices
#print axioms FarmerJohnson.CK.joinLiftSlices_liftSlice
#print axioms FarmerJohnson.CK.joinLiftSlices_mono
#print axioms FarmerJohnson.CK.nestedSlice_card
#print axioms FarmerJohnson.CK.liftProfile_assembleProfile
#print axioms FarmerJohnson.CK.liftProfile_fiber_card

module
public import APSS_MatrixSupportCounting
public import Mathlib.Logic.Relation
public section
open scoped BigOperators
namespace APSS
open Relation

variable {V : Type*} [DecidableEq V]

@[expose] def inducedAdjacent (N : V → Finset V) (U : Finset V) (a b : V) : Prop :=
  a ∈ U ∧ b ∈ U ∧ b ∈ N a

@[expose] noncomputable def supportComponent (N : V → Finset V) (U : Finset V) (a : V) : Finset V :=
  by classical exact U.filter fun b => ReflTransGen (inducedAdjacent N U) a b

@[expose] noncomputable def supportComponents (N : V → Finset V) (U : Finset V) : Finset (Finset V) :=
  U.image (supportComponent N U)

omit [DecidableEq V] in
theorem component_mem_self (N : V → Finset V) (U : Finset V) {a : V} (ha : a ∈ U) :
    a ∈ supportComponent N U a := by
  classical
  exact Finset.mem_filter.mpr ⟨ha,.refl⟩

omit [DecidableEq V] in
theorem component_subset (N : V → Finset V) (U : Finset V) (a : V) :
    supportComponent N U a ⊆ U := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq V] in
theorem component_eq_of_mem (N : V → Finset V) (U : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b)
    {a b : V} (hb : b ∈ supportComponent N U a) :
    supportComponent N U a = supportComponent N U b := by
  classical
  letI : Std.Symm (inducedAdjacent N U) := ⟨fun x y h => ⟨h.2.1,h.1,hsym x y h.2.2⟩⟩
  have H := (Finset.mem_filter.mp hb).2
  ext c
  simp only [supportComponent,Finset.mem_filter]
  exact ⟨fun h => ⟨h.1,(symm H).trans h.2⟩,fun h => ⟨h.1,H.trans h.2⟩⟩

theorem component_cutConnected (N : V → Finset V) (U : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b) (a : V) :
    CutConnected N (supportComponent N U a) := by
  classical
  let S := supportComponent N U a
  intro T hT ht
  by_contra! h
  obtain ⟨x,hx⟩ := hT
  obtain ⟨y,hy,he⟩ := Finset.ssubset_iff_exists_subset_erase.mp ht
  have hyT : y ∉ T := fun hy' => Finset.notMem_erase y S (he hy')
  have hxS := ht.subset hx
  have hS : S = supportComponent N U x := component_eq_of_mem N U hsym hxS
  have hxy := (Finset.mem_filter.mp (show y ∈ supportComponent N U x from hS ▸ hy)).2
  have H {z : V} (hz : ReflTransGen (inducedAdjacent N U) x z) : z ∈ T := by
    induction hz with
    | refl => exact hx
    | @tail b c hxb hbc ih =>
      have hcS : c ∈ S := by
        rw [hS]
        exact Finset.mem_filter.mpr ⟨hbc.2.1,hxb.tail hbc⟩
      by_contra hcT
      exact h b ih c hcS hcT hbc.2.2
  exact hyT (H hxy)

theorem supportComponents_nonempty (N : V → Finset V) (U : Finset V)
    {S : Finset V} (hS : S ∈ supportComponents N U) : S.Nonempty := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
  exact ⟨a,component_mem_self N U ha⟩

theorem supportComponents_cover (N : V → Finset V) (U : Finset V) :
    (supportComponents N U).biUnion id = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨S,hS,hxs⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hS
    exact component_subset N U a hxs
  · intro hx
    exact Finset.mem_biUnion.mpr ⟨supportComponent N U x,
      Finset.mem_image.mpr ⟨x,hx,rfl⟩,component_mem_self N U hx⟩

theorem supportComponents_disjoint (N : V → Finset V) (U : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b) :
    (↑(supportComponents N U) : Set (Finset V)).PairwiseDisjoint id := by
  intro S hS T hT hne
  apply Finset.disjoint_left.mpr
  intro x hxS hxT
  obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hS
  obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hT
  apply hne
  exact hea.symm.trans ((component_eq_of_mem N U hsym (hea.symm ▸ hxS)).trans
    ((component_eq_of_mem N U hsym (heb.symm ▸ hxT)).symm.trans heb))

theorem supportComponents_edge_same (N : V → Finset V) (U : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b) {S T : Finset V}
    (hS : S ∈ supportComponents N U) (hT : T ∈ supportComponents N U)
    {a b : V} (ha : a ∈ S) (hb : b ∈ T) (hab : b ∈ N a) : S = T := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hT
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hbS : b ∈ supportComponent N U x :=
    Finset.mem_filter.mpr ⟨hb'.1,ha'.2.tail ⟨ha'.1,hb'.1,hab⟩⟩
  exact (component_eq_of_mem N U hsym hbS).trans (component_eq_of_mem N U hsym hb).symm

/-- Each row touches at most one connected component of a fixed column level. -/
theorem matrix_components_row_unique {m n : ℕ} (B : Fin m → Fin n → ℝ)
    (U : Finset (Fin n)) {S T : Finset (Fin n)}
    (hS : S ∈ supportComponents (columnNeighbors B) U)
    (hT : T ∈ supportComponents (columnNeighbors B) U)
    (i : Fin m) (ha : ∃ a ∈ S, B i a ≠ 0) (hb : ∃ b ∈ T, B i b ≠ 0) : S = T := by
  obtain ⟨a,ha,hba⟩ := ha
  obtain ⟨b,hb,hbb⟩ := hb
  apply supportComponents_edge_same _ _ (columnNeighbors_symm B) hS hT ha hb
  exact Finset.mem_biUnion.mpr ⟨i,by simp [columnSupport,hba],by simp [rowSupport,hbb]⟩

theorem components_sum {V : Type*} [DecidableEq V]
    (N : V → Finset V) (U : Finset V)
    (hsym : ∀ a b, b ∈ N a → a ∈ N b) (w : V → ℝ) :
    ∑ S ∈ supportComponents N U, ∑ i ∈ S, w i = ∑ i ∈ U, w i := by
  have H := Finset.sum_biUnion (f := w) (supportComponents_disjoint N U hsym)
  rw [supportComponents_cover] at H
  exact H.symm

#print axioms component_mem_self
#print axioms component_subset
#print axioms component_eq_of_mem
#print axioms component_cutConnected
#print axioms supportComponents_nonempty
#print axioms supportComponents_cover
#print axioms supportComponents_disjoint
#print axioms supportComponents_edge_same
#print axioms matrix_components_row_unique
#print axioms components_sum
end APSS

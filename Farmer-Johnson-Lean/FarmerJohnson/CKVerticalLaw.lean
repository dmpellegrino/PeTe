import FarmerJohnson.CKFiniteEventProduct

/-! The law of a vertical fiber of a uniformly sampled permutation lift
is the uniform law of six independent permutations on a canonical K₄.
Orientation choices in the ambient base graph only invert some permutations,
which is a bijection on the uniform finite sample space. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

theorem finiteEventMass_embedding_coordinates
    {I J V : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype V] [Nonempty V] (e : I ↪ J) (P : (I → V) → Prop) :
    finiteEventMass (fun f : J → V => P (fun i => f (e i))) = finiteEventMass P := by
  classical
  let r : J → Prop := fun j => j ∈ Set.range e
  let a : I ≃ {j : J // r j} := Equiv.ofInjective e e.injective
  let b : ({j : J // r j} → V) ≃ (I → V) := Equiv.arrowCongr a.symm (Equiv.refl V)
  have hb : ∀ (g : {j : J // r j} → V) (i : I), b g i = g (a i) := by
    intro g i
    simp [b,Equiv.arrowCongr]
  have hR := finiteEventMass_restrict_coordinates r (fun g => P (b g))
  have hB := finiteEventMass_equiv b P
  have hC : finiteEventMass (fun f : J → V => P (b (fun i => f i.val))) = finiteEventMass P := by
    refine hR.trans ?_
    convert hB using 1; congr!
  have he : ∀ f : J → V, (fun i => f (e i)) = b (fun j => f j.val) := by
    intro f
    funext i
    rw [hb]
    rfl
  calc
    finiteEventMass (fun f : J → V => P (fun i => f (e i))) =
      finiteEventMass (fun f : J → V => P (b (fun i => f i.val))) :=
        finiteEventMass_congr _ _ (fun f => by rw [he f])
    _ = finiteEventMass P := hC

def K4Edge := {a : Fin 4 × Fin 4 // a.1 < a.2}

instance : Fintype K4Edge := by
  classical
  unfold K4Edge
  infer_instance
instance : DecidableEq K4Edge := Classical.decEq _

abbrev K4Assignments (n : ℕ) := K4Edge → Equiv.Perm (Fin n)

theorem k4_edge_card : Fintype.card K4Edge = 6 := by
  letI : Fintype K4Edge := by unfold K4Edge; infer_instance
  decide

variable {S : Type*} [Fintype S] (x : S)

theorem baseIndex_pair_ne (i j : Fin 4) (h : i ≠ j) :
    baseIndex (x,i) ≠ baseIndex (x,j) := fun he => h (congrArg Prod.snd (baseIndex_injective he))

def ambientK4Edge (e : K4Edge) : OrientedBaseEdge S := by
  classical
  by_cases h : baseIndex (x,e.val.1) < baseIndex (x,e.val.2)
  · exact ⟨((x,e.val.1),(x,e.val.2)),Or.inl ⟨rfl,e.property.ne⟩,h⟩
  · have h' := lt_of_le_of_ne (le_of_not_gt h)
        (Ne.symm (baseIndex_pair_ne x e.val.1 e.val.2 e.property.ne))
    exact ⟨((x,e.val.2),(x,e.val.1)),Or.inl ⟨rfl,e.property.ne'⟩,h'⟩

theorem ambientK4Edge_injective : Function.Injective (ambientK4Edge x) := by
  classical
  intro e f he
  have hv := congrArg Subtype.val he
  unfold ambientK4Edge at hv
  split at hv <;> split at hv
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.1.2) hv) (congrArg (fun p => p.2.2) hv)
  · have h1 := congrArg (fun p => p.1.2) hv
    have h2 := congrArg (fun p => p.2.2) hv
    change e.val.1 = f.val.2 at h1
    change e.val.2 = f.val.1 at h2
    have hn : e.val.2 ≤ e.val.1 := by rw [h1,h2]; exact f.property.le
    exact (not_lt_of_ge hn e.property).elim
  · have h1 := congrArg (fun p => p.1.2) hv
    have h2 := congrArg (fun p => p.2.2) hv
    change e.val.2 = f.val.1 at h1
    change e.val.1 = f.val.2 at h2
    have hn : e.val.2 ≤ e.val.1 := by rw [h1,h2]; exact f.property.le
    exact (not_lt_of_ge hn e.property).elim
  · apply Subtype.ext
    exact Prod.ext (congrArg (fun p => p.2.2) hv) (congrArg (fun p => p.1.2) hv)

def ambientK4Embedding : K4Edge ↪ OrientedBaseEdge S :=
  ⟨ambientK4Edge x,ambientK4Edge_injective x⟩

def correctK4 (n : ℕ) : K4Assignments n ≃ K4Assignments n where
  toFun f e := if baseIndex (x,e.val.1) < baseIndex (x,e.val.2) then f e else (f e).symm
  invFun f e := if baseIndex (x,e.val.1) < baseIndex (x,e.val.2) then f e else (f e).symm
  left_inv f := by funext e; by_cases h : baseIndex (x,e.val.1) < baseIndex (x,e.val.2) <;> simp [h]
  right_inv f := by funext e; by_cases h : baseIndex (x,e.val.1) < baseIndex (x,e.val.2) <;> simp [h]

def verticalAssignment {n : ℕ} (ξ : LiftAssignments S n) : K4Assignments n :=
  correctK4 x n (fun e => ξ (ambientK4Embedding x e))

theorem finiteEventMass_verticalAssignment {n : ℕ} (P : K4Assignments n → Prop) :
    finiteEventMass (fun ξ : LiftAssignments S n => P (verticalAssignment x ξ)) = finiteEventMass P := by
  classical
  have he := finiteEventMass_embedding_coordinates (ambientK4Embedding x)
    (fun f : K4Assignments n => P (correctK4 x n f))
  have hcorr := finiteEventMass_equiv (correctK4 x n) P
  exact he.trans hcorr

def stdK4Perm {n : ℕ} (ξ : K4Assignments n) (i j : Fin 4) : Equiv.Perm (Fin n) :=
  if h : i < j then ξ ⟨(i,j),h⟩ else if hj : j < i then (ξ ⟨(j,i),hj⟩).symm else Equiv.refl _

theorem stdK4Perm_inverse {n : ℕ} (ξ : K4Assignments n) (i j : Fin 4) (h : i ≠ j) :
    stdK4Perm ξ j i = (stdK4Perm ξ i j).symm := by
  rcases lt_or_gt_of_ne h with hl|hl
  · simp [stdK4Perm,hl,not_lt_of_gt hl]
  · simp [stdK4Perm,hl,not_lt_of_gt hl]

theorem stdK4Perm_vertical_of_lt {n : ℕ} (ξ : LiftAssignments S n) (i j : Fin 4) (h : i < j) :
    stdK4Perm (verticalAssignment x ξ) i j = (assignmentLift ξ).perm (x,i) (x,j) := by
  classical
  have hab : baseAdj ((x,i):LiftBase S) (x,j) := Or.inl ⟨rfl,h.ne⟩
  simp only [stdK4Perm,dif_pos h,verticalAssignment,correctK4,Equiv.coe_fn_mk,
    ambientK4Embedding,Function.Embedding.coeFn_mk]
  by_cases hb : baseIndex (x,i) < baseIndex (x,j)
  · simp only [hb,if_true]
    change ξ (ambientK4Edge x ⟨(i,j),h⟩) = orientedPerm ξ (x,i) (x,j)
    rw [orientedPerm,dif_pos ⟨hab,hb⟩]
    unfold ambientK4Edge
    simp only [hb,dif_pos]
  · simp only [hb,if_false]
    have hrev : baseIndex (x,j) < baseIndex (x,i) :=
      lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm (baseIndex_pair_ne x i j h.ne))
    change (ξ (ambientK4Edge x ⟨(i,j),h⟩)).symm = orientedPerm ξ (x,i) (x,j)
    rw [orientedPerm,dif_neg (fun q => hb q.2),dif_pos ⟨baseAdj_symm hab,hrev⟩]
    unfold ambientK4Edge
    simp [hb]

theorem stdK4Perm_vertical {n : ℕ} (ξ : LiftAssignments S n) (i j : Fin 4) (h : i ≠ j) :
    stdK4Perm (verticalAssignment x ξ) i j = (assignmentLift ξ).perm (x,i) (x,j) := by
  rcases lt_or_gt_of_ne h with hl|hl
  · exact stdK4Perm_vertical_of_lt x ξ i j hl
  · rw [stdK4Perm_inverse _ _ _ h.symm,stdK4Perm_vertical_of_lt x ξ j i hl]
    exact ((assignmentLift ξ).inverse (x,j) (x,i) (Or.inl ⟨rfl,h.symm⟩)).symm

def stdK4Adj {n : ℕ} (ξ : K4Assignments n) (a b : LiftFiber n) : Prop :=
  a.1 ≠ b.1 ∧ stdK4Perm ξ a.1 b.1 a.2 = b.2

theorem stdK4Adj_vertical {n : ℕ} (ξ : LiftAssignments S n) :
    stdK4Adj (verticalAssignment x ξ) = verticalAdj n (assignmentLift ξ) x := by
  funext a b
  unfold stdK4Adj verticalAdj
  apply propext
  exact and_congr_right (fun h => by rw [stdK4Perm_vertical x ξ a.1 b.1 h])

def stdK4Expanded {n : ℕ} (ξ : K4Assignments n) (h : ℝ) : Prop :=
  ∀ A : Finset (LiftFiber n), A.Nonempty →
    2*A.card ≤ Fintype.card (LiftFiber n) →
    h*(A.card:ℝ) ≤ (boundaryCount (stdK4Adj ξ) A:ℝ)

theorem stdK4Expanded_vertical {n : ℕ} (ξ : LiftAssignments S n) (h : ℝ) :
    stdK4Expanded (verticalAssignment x ξ) h ↔ fiberExpanded (assignmentLift ξ) x h := by
  unfold stdK4Expanded fiberExpanded
  rw [stdK4Adj_vertical x ξ]

theorem badExpansionEvent_mass_eq_stdK4 (n : ℕ) (h : ℝ) :
    finiteEventMass (badExpansionEvent S n x h) =
      finiteEventMass (fun ξ : K4Assignments n => ¬ stdK4Expanded ξ h) := by
  refine (finiteEventMass_congr _ _ (fun ξ => ?_)).trans
    (finiteEventMass_verticalAssignment x (fun ξ => ¬ stdK4Expanded ξ h))
  exact not_congr (stdK4Expanded_vertical x ξ h).symm

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_embedding_coordinates
#print axioms FarmerJohnson.CK.k4_edge_card
#print axioms FarmerJohnson.CK.baseIndex_pair_ne
#print axioms FarmerJohnson.CK.ambientK4Edge_injective
#print axioms FarmerJohnson.CK.finiteEventMass_verticalAssignment
#print axioms FarmerJohnson.CK.stdK4Perm_inverse
#print axioms FarmerJohnson.CK.stdK4Perm_vertical_of_lt
#print axioms FarmerJohnson.CK.stdK4Perm_vertical
#print axioms FarmerJohnson.CK.stdK4Adj_vertical
#print axioms FarmerJohnson.CK.stdK4Expanded_vertical
#print axioms FarmerJohnson.CK.badExpansionEvent_mass_eq_stdK4

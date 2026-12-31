import RosWeightedTailConstants
open Finset
namespace RosWeighted
noncomputable section

def listIndexEquiv (J : ℕ) : Fin J ≃ ↥(Icc 1 J : Finset ℕ) where
  toFun i := ⟨i.val+1,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  invFun j := ⟨j.val-1,by have := (mem_Icc.mp j.property); omega⟩
  left_inv i := by ext; simp
  right_inv j := by ext; have := (mem_Icc.mp j.property); simp; omega

def padListLength {J : ℕ} (l : Fin J → ℕ) (j : ℕ) : ℕ :=
  if h : j ∈ Icc 1 J then l ((listIndexEquiv J).symm ⟨j,h⟩) else 0

theorem padListLength_at {J : ℕ} (l : Fin J → ℕ) (j : ↥(Icc 1 J : Finset ℕ)) :
    padListLength l j.val = l ((listIndexEquiv J).symm j) := by
  simp [padListLength,j.property]

def padListFunction {J : ℕ} (l : Fin J → ℕ) {Y : Type} (q : (j : Fin J) → Y → Fin (l j)) :
    (j : ↥(Icc 1 J : Finset ℕ)) → Y → Fin (padListLength l j.val) :=
  fun j y => Fin.cast (padListLength_at l j).symm (q ((listIndexEquiv J).symm j) y)

def padListValues {J : ℕ} (l : Fin J → ℕ) {Y : Type} (w : (j : Fin J) → Fin (l j) → Y) :
    (j : ↥(Icc 1 J : Finset ℕ)) → Fin (padListLength l j.val) → Y :=
  fun j y => w ((listIndexEquiv J).symm j) (Fin.cast (padListLength_at l j) y)

theorem padList_eval {J : ℕ} (l : Fin J → ℕ) {X Y : Type}
    (q : (j : Fin J) → X → Fin (l j)) (w : (j : Fin J) → Fin (l j) → Y)
    (j : ↥(Icc 1 J : Finset ℕ)) (s : X) :
    padListValues l w j (padListFunction l q j s) =
      w ((listIndexEquiv J).symm j) (q ((listIndexEquiv J).symm j) s) := by
  simp [padListValues,padListFunction]

def phaseReindex {I I' X : Type} (e : I ≃ I') : PhaseSpace I X ≃ PhaseSpace I' X :=
  (Equiv.arrowCongr e (Equiv.refl (Equiv.Perm X))).prodCongr
    (Equiv.arrowCongr (e.prodCongr (Equiv.refl X)) (Equiv.refl (Fin 4)))

theorem phaseReindex_perm {I I' X : Type} (e : I ≃ I') (ω : PhaseSpace I X)
    (i : I') : (phaseReindex e ω).1 i = ω.1 (e.symm i) := rfl

theorem phaseReindex_phase {I I' X : Type} (e : I ≃ I') (ω : PhaseSpace I X)
    (i : I') (s : X) : (phaseReindex e ω).2 (i,s) = ω.2 (e.symm i,s) := rfl

theorem phaseRow_reindex {I I' X : Type} [Fintype I] [Fintype I']
    (e : I ≃ I') (w : I → X → ℂ) (ω : PhaseSpace I X) (s : X) :
    phaseRow (fun i x => w (e.symm i) x) (phaseReindex e ω) s = phaseRow w ω s := by
  unfold phaseRow
  simp only [phaseReindex_perm,phaseReindex_phase]
  exact e.symm.sum_comp (fun i => phaseScalar (ω.2 (i,s))*w i (ω.1 i s))

#print axioms padList_eval
#print axioms phaseRow_reindex
end
end RosWeighted

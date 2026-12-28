import FarmerJohnson.CKWeightedLiftExistence
import FarmerJohnson.CKEdgeRealization

open scoped NNReal
namespace FarmerJohnson.CK
noncomputable section
variable {S : Type*} [Fintype S] {n : ℕ}

def liftVertexIndex : LiftVertex S n → Fin (Fintype.card (LiftVertex S n)) :=
  Fintype.equivFin _

def LiftEdge (P : PermutationLift S n) :=
  {e : LiftVertex S n × LiftVertex S n //
    liftAdj n P e.1 e.2 ∧ liftVertexIndex e.1 < liftVertexIndex e.2}

instance (P : PermutationLift S n) : Finite (LiftEdge P) := by
  unfold LiftEdge
  infer_instance

def liftEdgeStart (P : PermutationLift S n) (e : LiftEdge P) : LiftVertex S n := e.val.1

def liftEdgeEnd (P : PermutationLift S n) (e : LiftEdge P) : LiftVertex S n := e.val.2

theorem liftEdge_adj (P : PermutationLift S n) (e : LiftEdge P) :
    (liftGraph n P).Adj (liftEdgeStart P e) (liftEdgeEnd P e) := e.property.1

theorem exists_liftEdge_of_adj (P : PermutationLift S n) {u v : LiftVertex S n}
    (h : (liftGraph n P).Adj u v) :
    ∃ e : LiftEdge P, (liftEdgeStart P e = u ∧ liftEdgeEnd P e = v) ∨
      (liftEdgeStart P e = v ∧ liftEdgeEnd P e = u) := by
  have hne : u ≠ v := fun he => (liftAdj_irrefl n P u) (he ▸ h)
  have hidx : liftVertexIndex u ≠ liftVertexIndex v :=
    fun he => hne ((Fintype.equivFin (LiftVertex S n)).injective he)
  rcases lt_or_gt_of_ne hidx with hlu | hlv
  · exact ⟨⟨(u,v),h,hlu⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨(v,u),liftAdj_symm n P h,hlv⟩,Or.inr ⟨rfl,rfl⟩⟩

variable [MetricSpace S]

def liftEdgeLength (P : PermutationLift S n) (δ : ℝ) (e : LiftEdge P) : ℝ :=
  liftWeight δ (liftEdgeStart P e) (liftEdgeEnd P e)

variable (P : PermutationLift S n) (δ ε : ℝ)
variable (he : 0<ε) (hw : ∀ u v : LiftVertex S n, ε ≤ liftWeight δ u v)
variable (hc : (liftGraph n P).Preconnected)

def liftVertexMetric : MetricSpace (LiftVertex S n) :=
  weightedVertexMetric (G:=liftGraph n P) (liftWeight δ) ε he (fun u v _ => hw u v)
    hc (liftWeight_symm δ)

theorem liftEdge_dist_le :
    letI := liftVertexMetric P δ ε he hw hc
    ∀ e : LiftEdge P, dist (liftEdgeStart P e) (liftEdgeEnd P e) ≤ liftEdgeLength P δ e := by
  letI := liftVertexMetric P δ ε he hw hc
  intro e
  exact weightedDist_adj_le (liftWeight δ) ε he (fun u v _ => hw u v) (liftEdge_adj P e)

include he hw in
theorem liftEdge_length_pos (e : LiftEdge P) : 0 < liftEdgeLength P δ e :=
  he.trans_le (hw _ _)

abbrev LiftRealization := EdgePoint (LiftVertex S n) (LiftEdge P) (liftEdgeLength P δ)

def liftRealizationMetric : MetricSpace (LiftRealization P δ) := by
  letI := liftVertexMetric P δ ε he hw hc
  exact EdgePoint.edgeMetric (liftEdgeStart P) (liftEdgeEnd P) (liftEdge_dist_le P δ ε he hw hc)

theorem liftRealization_compact :
    letI := liftRealizationMetric P δ ε he hw hc
    CompactSpace (LiftRealization P δ) := by
  letI := liftVertexMetric P δ ε he hw hc
  exact EdgePoint.edgeCompact (liftEdgeStart P) (liftEdgeEnd P)
    (liftEdge_dist_le P δ ε he hw hc) (liftEdge_length_pos P δ ε he hw)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.liftEdge_adj
#print axioms FarmerJohnson.CK.exists_liftEdge_of_adj
#print axioms FarmerJohnson.CK.liftEdge_dist_le
#print axioms FarmerJohnson.CK.liftEdge_length_pos
#print axioms FarmerJohnson.CK.liftRealization_compact

import FarmerJohnson.CKKuratowski
import FarmerJohnson.CKTubeGlobal
import FarmerJohnson.CKSupTestingRecovery

/-! Geometric graph realizations are converted into exact whole-space
finite sup-norm test packages. The extension is the actual tube cutoff
composed with the finite coordinatewise McShane map. -/
open scoped BigOperators NNReal
open Set Metric
namespace FarmerJohnson.CK
noncomputable section

variable {S G X : Type*} [PseudoMetricSpace S] [MetricSpace G]
  [NormedAddCommGroup X]

/-- The geometric output of the metric graph construction, isolated
from all extension and summability conclusions. -/
structure MetricGraphRealization (lab : S → X) (G : Type*) [MetricSpace G]
    (a δ q B : ℝ) where
  m : ℕ
  mpos : 0 < m
  vertex : S → Fin m → G
  b : G → X
  bLip : LipschitzWith 1 b
  bBound : ∀ g, ‖b g‖ ≤ B
  vertex_value : ∀ x v, b (vertex x v) = lab x
  localTrees : ∀ g : G, MetricTreeAxioms (Metric.closedBall g a)
  adj : S → Fin m → Fin m → Prop
  vertical : ∀ x v w, adj x v w → dist (vertex x v) (vertex x w) ≤ δ
  matching : S → S → (Fin m ≃ Fin m)
  horizontal : ∀ x y v, dist (vertex x v) (vertex y (matching x y v)) ≤ dist x y
  expansion : ∀ x (A : Finset (Fin m)), 2*A.card ≤ m →
    q*(A.card:ℝ) ≤ ((closedNbrs (adj x) A).card:ℝ)

variable {lab : S → X} [Fintype S] [CompactSpace G] [NormedSpace ℝ X]

set_option maxHeartbeats 1500000 in
theorem graph_realisaton_to_fiber_sup_test (o : S) (ho : lab o = 0)
    (ρ B η δ q : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B) (hη : 0 < η)
    (hcut : B/ρ ≤ η)
    (P : MetricGraphRealization lab G ((1+η)*(2*((1+η)+1)/((1+η)-1)+1)*ρ) δ q B) :
    Nonempty (FiberSupTest lab (1+2*η) δ q) := by
  classical
  let L : NNReal := ⟨1+η,by linarith⟩
  have hL : 1 < (L:ℝ) := by dsimp [L]; linarith
  let I := S × Fin P.m
  letI : Nonempty I := ⟨(o,⟨0,P.mpos⟩)⟩
  letI : Nonempty G := ⟨P.vertex o ⟨0,P.mpos⟩⟩
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  have hn : 0 < n := Fintype.card_pos
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let v (i : Fin n) : G := P.vertex (e i).1 (e i).2
  let root : Fin n := e.symm (o,⟨0,P.mpos⟩)
  let c : ℝ := 1+2*η
  have hc : 0 < c := by dsimp [c]; linarith
  have hbudget : (L:ℝ)+B/ρ ≤ c := by dsimp [L,c]; linarith
  have hbudget0 : 0 ≤ (L:ℝ)+B/ρ := by positivity
  obtain ⟨Fraw,hFraw,hFrawLip⟩ := graph_global_extension_of_localTrees
    (graphKuratowski : G → C(G,ℝ)) graphKuratowski_isometry ρ B hρ hB L hL
    P.localTrees P.b P.bLip P.bBound
  let F (z : Fin n → ℝ) := Fraw (coordinateExtension v root (c⁻¹ • z))
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [NNReal.coe_one,one_mul]
    calc
      dist (F z) (F w) ≤ ((L:ℝ)+B/ρ) *
        dist (coordinateExtension v root (c⁻¹ • z)) (coordinateExtension v root (c⁻¹ • w)) :=
        hFrawLip _ _
      _ ≤ ((L:ℝ)+B/ρ) * dist (c⁻¹ • z) (c⁻¹ • w) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [NNReal.coe_one,one_mul] using
            (coordinateExtension_lipschitz v root).dist_le_mul (c⁻¹ • z) (c⁻¹ • w)) hbudget0
      _ ≤ c * dist (c⁻¹ • z) (c⁻¹ • w) := mul_le_mul_of_nonneg_right hbudget dist_nonneg
      _ = dist z w := by
        rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
          ← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul,dist_eq_norm]
  let point (x : S) (k : Fin P.m) : Fin n → ℝ :=
    c • vertexCoordinates v root (e.symm (x,k))
  have hpoint (x : S) (k : Fin P.m) : F (point x k) = lab x := by
    dsimp only [F,point]
    rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul,coordinateExtension_at_vertex,hFraw]
    change P.b (P.vertex (e (e.symm (x,k))).1 (e (e.symm (x,k))).2) = _
    rw [e.apply_symm_apply,P.vertex_value]
  have hpoint0 : point o ⟨0,P.mpos⟩ = 0 := by
    change c • vertexCoordinates v root root = 0
    rw [vertexCoordinates_root,smul_zero]
  have hF0 : F 0 = 0 := by
    rw [← hpoint0,hpoint,ho]
  have hdist (x y : S) (i j : Fin P.m) :
      dist (point x i) (point y j) = c*dist (P.vertex x i) (P.vertex y j) := by
    dsimp only [point]
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hc.le,← dist_eq_norm,
      vertexCoordinates_dist]
    change c*dist (P.vertex (e (e.symm (x,i))).1 (e (e.symm (x,i))).2)
      (P.vertex (e (e.symm (y,j))).1 (e (e.symm (y,j))).2) = _
    simp only [Equiv.apply_symm_apply]
  exact ⟨{
    n := n
    npos := hn
    m := P.m
    mpos := P.mpos
    F := F
    FLip := hF
    Fzero := hF0
    point := point
    point_value := hpoint
    adj := P.adj
    vertical := fun x i j hij => by rw [hdist]; exact mul_le_mul_of_nonneg_left (P.vertical x i j hij) hc.le
    matching := P.matching
    horizontal := fun x y i => by rw [hdist]; exact mul_le_mul_of_nonneg_left (P.horizontal x y i) hc.le
    expansion := P.expansion }⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.graph_realisaton_to_fiber_sup_test

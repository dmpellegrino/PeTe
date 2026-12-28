import FarmerJohnson.CKLiftWeights
import Mathlib.Topology.MetricSpace.Basic

/-! Positive weighted path metric on the vertices of a connected graph. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V}
variable (w : V → V → ℝ)

theorem walkWeight_append {a b c : V} (p : G.Walk a b) (q : G.Walk b c) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp [walkWeight,SimpleGraph.Walk.append]
  | cons h p ih => simp [walkWeight,SimpleGraph.Walk.append,ih,add_assoc]

theorem walkWeight_reverseAux (hs : ∀ a b, w a b = w b a)
    {a b c : V} (p : G.Walk a b) (q : G.Walk a c) :
    walkWeight w (p.reverseAux q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp [walkWeight,SimpleGraph.Walk.reverseAux]
  | @cons a b c' h p ih =>
    simp only [SimpleGraph.Walk.reverseAux,ih,walkWeight]
    rw [hs b a]
    ring

theorem walkWeight_reverse (hs : ∀ a b, w a b = w b a) {a b : V} (p : G.Walk a b) :
    walkWeight w p.reverse = walkWeight w p := by
  simp [SimpleGraph.Walk.reverse,walkWeight_reverseAux w hs,walkWeight]

def weightValues (a b : V) : Set ℝ := Set.range (fun p : G.Walk a b => walkWeight w p)

def weightedDist (a b : V) : ℝ := sInf (weightValues (G:=G) w a b)

variable (m : ℝ) (hm : 0<m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b)
    (hc : G.Preconnected)

include hm hw

theorem weightValues_bddBelow (a b : V) :
    BddBelow (weightValues (G:=G) w a b) := by
  refine ⟨0,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (mul_nonneg (Nat.cast_nonneg _) hm.le).trans (walkWeight_lower w m hw p)

theorem weightedDist_le_weight {a b : V} (p : G.Walk a b) :
    weightedDist (G:=G) w a b ≤ walkWeight w p :=
  csInf_le (weightValues_bddBelow w m hm hw a b) ⟨p,rfl⟩

include hc

theorem weightedDist_nonneg (a b : V) : 0 ≤ weightedDist (G:=G) w a b := by
  obtain ⟨p⟩ := hc a b
  have hp : (weightValues (G:=G) w _ _).Nonempty := ⟨_, ⟨p,rfl⟩⟩
  apply le_csInf hp
  rintro _ ⟨q,rfl⟩
  exact (mul_nonneg (Nat.cast_nonneg _) hm.le).trans (walkWeight_lower w m hw q)

theorem weightedDist_self (a : V) : weightedDist (G:=G) w a a = 0 := by
  exact le_antisymm (weightedDist_le_weight w m hm hw (.nil : G.Walk a a))
    (weightedDist_nonneg w m hm hw hc a a)

omit hm hw hc in
theorem weightedDist_comm (hs : ∀ a b, w a b = w b a) (a b : V) :
    weightedDist (G:=G) w a b = weightedDist (G:=G) w b a := by
  unfold weightedDist
  congr 1
  ext r
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.reverse,walkWeight_reverse w hs p⟩
  · rintro ⟨p,rfl⟩
    exact ⟨p.reverse,walkWeight_reverse w hs p⟩

theorem weightedDist_triangle (a b c : V) :
    weightedDist (G:=G) w a c ≤ weightedDist (G:=G) w a b + weightedDist (G:=G) w b c := by
  obtain ⟨p⟩ := hc a b
  obtain ⟨q⟩ := hc b c
  apply sub_le_iff_le_add.mp
  have hp : (weightValues (G:=G) w _ _).Nonempty := ⟨_, ⟨p,rfl⟩⟩
  apply le_csInf hp
  rintro _ ⟨p',rfl⟩
  have h : weightedDist (G:=G) w a c - walkWeight w p' ≤ weightedDist (G:=G) w b c := by
    have hq : (weightValues (G:=G) w b c).Nonempty := ⟨_, ⟨q,rfl⟩⟩
    apply le_csInf hq
    rintro _ ⟨q',rfl⟩
    apply sub_le_iff_le_add.mpr
    rw [add_comm,← walkWeight_append]
    exact weightedDist_le_weight w m hm hw _
  linarith

theorem weightedDist_pos_of_ne {a b : V} (h : a ≠ b) :
    m ≤ weightedDist (G:=G) w a b := by
  obtain ⟨p⟩ := hc a b
  have hp : (weightValues (G:=G) w _ _).Nonempty := ⟨_, ⟨p,rfl⟩⟩
  apply le_csInf hp
  rintro _ ⟨q,rfl⟩
  obtain ⟨z,he,q',rfl⟩ := q.exists_eq_cons_of_ne h
  have hq : (1:ℝ) ≤ (SimpleGraph.Walk.cons he q').length := by
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) q'.length]
  exact (show m ≤ (SimpleGraph.Walk.cons he q').length*m from by
    simpa using mul_le_mul_of_nonneg_right hq hm.le).trans (walkWeight_lower w m hw _)

def weightedVertexMetric (hs : ∀ a b, w a b = w b a) : MetricSpace V where
  dist := weightedDist (G:=G) w
  dist_self := weightedDist_self w m hm hw hc
  dist_comm := weightedDist_comm w hs
  dist_triangle := weightedDist_triangle w m hm hw hc
  eq_of_dist_eq_zero := by
    intro a b hab
    classical
    by_contra! hn
    have h := weightedDist_pos_of_ne w m hm hw hc hn
    change weightedDist (G:=G) w a b = 0 at hab
    linarith

omit hc in
theorem weightedDist_adj_le {a b : V} (h : G.Adj a b) :
    weightedDist (G:=G) w a b ≤ w a b := by
  simpa [walkWeight] using weightedDist_le_weight w m hm hw
    (.cons h .nil : G.Walk a b)

omit hm hw in
theorem weightedDist_label {X : Type*} [PseudoMetricSpace X] (lab : V → X)
    (h : ∀ a b, G.Adj a b → dist (lab a) (lab b) ≤ w a b) (a b : V) :
    dist (lab a) (lab b) ≤ weightedDist (G:=G) w a b := by
  obtain ⟨p⟩ := hc a b
  have hp : (weightValues (G:=G) w _ _).Nonempty := ⟨_, ⟨p,rfl⟩⟩
  apply le_csInf hp
  rintro _ ⟨q,rfl⟩
  exact walkWeight_ge_dist lab w h q

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walkWeight_append
#print axioms FarmerJohnson.CK.walkWeight_reverseAux
#print axioms FarmerJohnson.CK.walkWeight_reverse
#print axioms FarmerJohnson.CK.weightValues_bddBelow
#print axioms FarmerJohnson.CK.weightedDist_le_weight
#print axioms FarmerJohnson.CK.weightedDist_nonneg
#print axioms FarmerJohnson.CK.weightedDist_self
#print axioms FarmerJohnson.CK.weightedDist_comm
#print axioms FarmerJohnson.CK.weightedDist_triangle
#print axioms FarmerJohnson.CK.weightedDist_pos_of_ne
#print axioms FarmerJohnson.CK.weightedDist_adj_le
#print axioms FarmerJohnson.CK.weightedDist_label

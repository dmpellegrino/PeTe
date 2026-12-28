import FarmerJohnson.CKWeightedGeodesic

/-! Positive edges rule out repeated vertices in shortest walks. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} {G : SimpleGraph V}
variable (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b)
include hm hw

theorem walkWeight_nonneg {u v : V} (p : G.Walk u v) : 0 ≤ walkWeight w p :=
  (mul_nonneg (Nat.cast_nonneg _) hm.le).trans (walkWeight_lower w m hw p)

variable [DecidableEq V]

theorem walkWeight_dropUntil_le {u v z : V} (p : G.Walk u v) (h : z ∈ p.support) :
    walkWeight w (p.dropUntil z h) ≤ walkWeight w p := by
  have hh := walkWeight_nonneg w m hm hw (p.takeUntil z h)
  have he := walkWeight_append w (p.takeUntil z h) (p.dropUntil z h)
  rw [SimpleGraph.Walk.take_spec] at he
  linarith

theorem walkWeight_bypass_le {u v : V} (p : G.Walk u v) : walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => rfl
  | @cons u v z h p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hh := walkWeight_dropUntil_le w m hm hw p.bypass hs
      simp only [walkWeight]
      linarith [hw u v h]
    · simp only [walkWeight]
      linarith

omit hm hw in
theorem bypass_eq_of_isPath {u v : V} (p : G.Walk u v) (h : p.IsPath) : p.bypass = p := by
  induction p with
  | nil => rfl
  | @cons u v z hu p ih =>
    obtain ⟨hp,hup⟩ := (SimpleGraph.Walk.cons_isPath_iff hu p).mp h
    simp [SimpleGraph.Walk.bypass,ih hp,hup]

theorem walkWeight_bypass_lt_of_not_isPath {u v : V} (p : G.Walk u v) (h : ¬p.IsPath) :
    walkWeight w p.bypass < walkWeight w p := by
  induction p with
  | nil => simp at h
  | @cons u v z hu p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hh := walkWeight_dropUntil_le w m hm hw p.bypass hs
      have hle := walkWeight_bypass_le w m hm hw p
      simp only [walkWeight]
      linarith [hw u v hu]
    · have hnp : ¬p.IsPath := by
        intro hp
        have hb : p.bypass = p := bypass_eq_of_isPath p hp
        apply h
        exact hp.cons (by rwa [←hb])
      simp only [walkWeight]
      linarith [ih hnp]

theorem isPath_of_weightedDist_walk {u v : V} (p : G.Walk u v)
    (hp : walkWeight w p = weightedDist (G:=G) w u v) : p.IsPath := by
  by_contra h
  have hlt := walkWeight_bypass_lt_of_not_isPath w m hm hw p h
  have hle := weightedDist_le_weight w m hm hw p.bypass
  linarith

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.walkWeight_nonneg
#print axioms FarmerJohnson.CK.walkWeight_dropUntil_le
#print axioms FarmerJohnson.CK.walkWeight_bypass_le
#print axioms FarmerJohnson.CK.bypass_eq_of_isPath
#print axioms FarmerJohnson.CK.walkWeight_bypass_lt_of_not_isPath
#print axioms FarmerJohnson.CK.isPath_of_weightedDist_walk

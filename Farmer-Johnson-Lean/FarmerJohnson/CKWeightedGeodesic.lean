import FarmerJohnson.CKWeightedVertexMetric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! Positive lower edge length makes the minimum walk length attained. -/
namespace FarmerJohnson.CK
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable (w : V → V → ℝ) (m : ℝ) (hm : 0 < m)
    (hw : ∀ a b, G.Adj a b → m ≤ w a b)

include hm hw

theorem weightValues_sublevel_finite (a b : V) (C : ℝ) :
    (weightValues (G:=G) w a b ∩ Set.Iic C).Finite := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨N,hN⟩ := exists_nat_gt (C/m)
  apply Set.Finite.subset ((G.finsetWalkLengthLT N a b).finite_toSet.image (fun p => walkWeight w p))
  rintro _ ⟨⟨p,rfl⟩,hp⟩
  refine ⟨p,?_ ,rfl⟩
  have hh : (p.length:ℝ) * m ≤ C := (walkWeight_lower w m hw p).trans hp
  have hn : (p.length:ℝ) < N := lt_of_le_of_lt ((le_div_iff₀ hm).mpr hh) hN
  exact SimpleGraph.mem_finsetWalkLengthLT_iff.mpr (by exact_mod_cast hn)

theorem exists_weightedDist_walk (hc : G.Preconnected) (a b : V) :
    ∃ p : G.Walk a b, walkWeight w p = weightedDist (G:=G) w a b := by
  obtain ⟨p⟩ := hc a b
  let S := weightValues (G:=G) w a b ∩ Set.Iic (walkWeight w p)
  have hS : S.Nonempty := ⟨_,⟨⟨p,rfl⟩,(show walkWeight w p ≤ walkWeight w p from le_rfl)⟩⟩
  have hfin : S.Finite := weightValues_sublevel_finite w m hm hw a b _
  obtain ⟨⟨q,hq⟩,hq'⟩ := hS.csInf_mem hfin
  refine ⟨q,?_⟩
  apply le_antisymm _ (weightedDist_le_weight w m hm hw q)
  apply le_csInf (show (weightValues (G:=G) w a b).Nonempty from ⟨_,⟨p,rfl⟩⟩)
  rintro _ ⟨r,rfl⟩
  change walkWeight w q = sInf S at hq
  change sInf S ≤ walkWeight w p at hq'
  change walkWeight w q ≤ walkWeight w r
  rw [hq]
  by_cases hr : walkWeight w r ≤ walkWeight w p
  · exact csInf_le hfin.bddBelow ⟨⟨r,rfl⟩,hr⟩
  · exact hq'.trans (le_of_not_ge hr)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.weightValues_sublevel_finite
#print axioms FarmerJohnson.CK.exists_weightedDist_walk

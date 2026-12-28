import FarmerJohnson.CKLiftAssignments

/-! Finite uniform event probabilities and the deterministic intersection
step of the random-lift construction. Limit estimates remain explicit. -/
open scoped BigOperators
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

def finiteEventMass {U : Type*} [Fintype U] (P : U → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter P).card:ℝ) / Fintype.card U

theorem finiteEventMass_nonneg {U : Type*} [Fintype U] (P : U → Prop) :
    0 ≤ finiteEventMass P := by unfold finiteEventMass; positivity

theorem finiteEventMass_mono {U : Type*} [Fintype U] (P Q : U → Prop)
    (h : ∀ u, P u → Q u) : finiteEventMass P ≤ finiteEventMass Q := by
  classical
  unfold finiteEventMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hc : (Finset.univ.filter P).card ≤ (Finset.univ.filter Q).card :=
    Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h u (Finset.mem_filter.mp hu).2⟩)
  exact_mod_cast hc

theorem finiteEventMass_union_le {U I : Type*} [Fintype U] [Fintype I]
    (P : I → U → Prop) : finiteEventMass (fun u => ∃ i, P i u) ≤ ∑ i, finiteEventMass (P i) := by
  classical
  unfold finiteEventMass
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have he : (Finset.univ.filter fun u => ∃ i, P i u) =
      Finset.univ.biUnion (fun i : I => Finset.univ.filter (P i)) := by
    ext u
    simp
  have hc : (Finset.univ.filter fun u => ∃ i, P i u).card ≤ ∑ i, (Finset.univ.filter (P i)).card := by
    rw [he]
    exact Finset.card_biUnion_le
  have hh : ((Finset.univ.filter fun u => ∃ i, P i u).card:ℝ) ≤ ∑ i, ((Finset.univ.filter (P i)).card:ℝ) := by exact_mod_cast hc
  convert hh using 1; congr 1; congr 1; ext u; simp

theorem finiteEventMass_intersection {U I : Type*} [Fintype U] [Fintype I]
    (G : U → Prop) (B : I → U → Prop)
    (h : ∑ i, finiteEventMass (B i) < finiteEventMass G) :
    ∃ u, G u ∧ ∀ i, ¬ B i u := by
  classical
  by_contra hbad
  have hsub : ∀ u, G u → ∃ i, B i u := by
    intro u hu
    by_contra! hnot
    exact hbad ⟨u,hu,hnot⟩
  exact (not_lt_of_ge ((finiteEventMass_mono G _ hsub).trans
    (finiteEventMass_union_le B))) h

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.finiteEventMass_nonneg
#print axioms FarmerJohnson.CK.finiteEventMass_mono
#print axioms FarmerJohnson.CK.finiteEventMass_union_le
#print axioms FarmerJohnson.CK.finiteEventMass_intersection

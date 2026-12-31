import RosWeightedEndpointMiddle
open Finset
namespace RosWeighted
noncomputable section

/-- A top set of prescribed cardinality, with distinguished largest
entry and every inside entry at least every outside entry. -/
theorem endpoint_top_set {I : Type} [Fintype I] [DecidableEq I]
    (a : I → ℝ) (s : ℕ) (hs : 0 < s) (hsn : s ≤ Fintype.card I) :
    ∃ S : Finset I, ∃ i∈S, S.card=s ∧
      (∀ k∈S, a k≤a i) ∧ (∀ k∈S, ∀ l∉ S, a l≤a k) := by
  classical
  obtain ⟨e,he⟩ := decreasing_enumeration a
  let f : Fin s ↪ I := ⟨fun k => e ⟨k.val,k.isLt.trans_le hsn⟩,
    fun x y h => Fin.ext (congrArg (fun k : Fin (Fintype.card I)=>k.val) (e.injective h))⟩
  let S := (univ : Finset (Fin s)).map f
  let i := f ⟨0,hs⟩
  have hcard : S.card=s := by simp [S]
  have hi : i∈S := mem_map.mpr ⟨⟨0,hs⟩,mem_univ _,rfl⟩
  have hinside (k : I) (hk : k∈S) : (e.symm k).val<s := by
    obtain ⟨l,_,rfl⟩ := mem_map.mp hk
    change (e.symm (e ⟨l.val,l.isLt.trans_le hsn⟩)).val<s
    simpa using l.isLt
  have hout (l : I) (hl : l∉S) : s≤(e.symm l).val := by
    by_cases hh : s≤(e.symm l).val
    · exact hh
    have h : (e.symm l).val<s := lt_of_not_ge hh
    exfalso
    apply hl
    exact mem_map.mpr ⟨⟨(e.symm l).val,h⟩,mem_univ _,by
      change e ⟨(e.symm l).val,h.trans_le hsn⟩ = l
      exact e.apply_symm_apply l⟩
  refine ⟨S,i,hi,hcard,?_,?_⟩
  · intro k hk
    have h := he ⟨0,hs.trans_le hsn⟩ (e.symm k) (by exact Nat.zero_le _)
    simpa [i,f] using h
  · intro k hk l hl
    have h := he (e.symm k) (e.symm l) ((hinside k hk).le.trans (hout l hl))
    simpa using h

#print axioms endpoint_top_set
end
end RosWeighted

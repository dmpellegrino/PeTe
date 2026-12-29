import RoundF
namespace TypicalBH
open Real Finset

theorem netF (ι : Type) [Fintype ι] [DecidableEq ι] {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ G : Finset (ι → Circle), G.card ≤ (⌈2*π/r⌉₊+1)^Fintype.card ι ∧
      ∀ f : (ι → Circle) → ℂ,
        (∀ y k, ∃ A B : ℂ, ∀ u : Circle, f (Function.update y k u) = A+B*(u:ℂ)) →
        ∀ y, ∃ z ∈ G, (1-r^2)^Fintype.card ι * ‖f y‖ ≤ ‖f z‖ := by
  classical
  obtain ⟨U, hU, hround⟩ := roundF hr
  let cast : (ι → ↥U) → ι → Circle := fun w i => (w i).val
  refine ⟨univ.image cast, card_image_le.trans ?_, ?_⟩
  · rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.pow_le_pow_left hU _
  intro f hf y
  have aux (S : Finset ι) : ∃ z : ι → Circle,
      (∀ i ∈ S, z i ∈ U) ∧ (1-r^2)^S.card * ‖f y‖ ≤ ‖f z‖ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨y, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨z, hz, hbound⟩ := ih
      obtain ⟨A,B,hAB⟩ := hf z i
      obtain ⟨w,hw,he⟩ := hround A B (z i)
      refine ⟨Function.update z i w, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa using hw
        · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
          exact hz j hj
      · rw [card_insert_of_notMem hi, pow_succ', mul_assoc, hAB]
        rw [← hAB (z i), Function.update_eq_self] at he
        exact (mul_le_mul_of_nonneg_left hbound (by nlinarith : 0 ≤ 1-r^2)).trans he
  obtain ⟨z,hz,hb⟩ := aux univ
  refine ⟨z, ?_, by simpa using hb⟩
  exact mem_image.mpr ⟨(fun i => ⟨z i, hz i (mem_univ i)⟩), mem_univ _, rfl⟩

#print axioms netF
end TypicalBH

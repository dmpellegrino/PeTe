import LPChunks.RootedLayerMass
import LPChunks.RootedColumnDictionary

open scoped BigOperators

namespace PTHeight
open PTGraphs Finset

variable {M n : ℕ}

def reverseColumnIndex (hn : 0 < n) (k : ℕ) : Fin n :=
  ⟨n-1-k, by omega⟩

/-- The input dictionary at a clipping stage uses the reversed concrete
layer. Off the retained set there are no rooted records. -/
noncomputable def columnStageDictionary
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (k : ℕ) (i : Fin M) : Finset (ProfiledRecord (Fin M) (Fin n)) := by
  classical
  let t := reverseColumnIndex hn k
  exact if i ∈ S then columnRootedDictionary (L t) S t i else ∅

theorem column_stage_dictionary_nonzero
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (k : ℕ) (i : Fin M) (r : ProfiledRecord (Fin M) (Fin n))
    (hr : r ∈ columnStageDictionary L S hn k i) : r.2 ≠ 0 := by
  classical
  unfold columnStageDictionary at hr
  split at hr
  · unfold columnRootedDictionary at hr
    obtain ⟨z,_,rfl⟩ := mem_image.mp hr
    exact column_atom_profile_nonzero _ _ _ _ _
  · simp at hr

theorem column_stage_dictionary_mass
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (u : ℝ) (d W : Fin n → ℝ)
    (hL : ∀ t, (L t).Valid u (d t)) (hS : ∀ t, S ⊆ (L t).labels)
    (hW : ∀ t, d t * (1+2/u^4) ≤ Real.exp (W t))
    (k : ℕ) (i : Fin M) :
    ∑ r ∈ columnStageDictionary L S hn k i, Real.exp (-layerCost W r.2) ≤ 1 := by
  classical
  let t := reverseColumnIndex hn k
  by_cases hi : i ∈ S
  · unfold columnStageDictionary
    simp only [if_pos hi]
    apply column_rooted_mass
    have hd := ((hL t).2.1 i (hS t hi)).2.2
    exact (mul_le_mul hd (hL t).1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd)).trans (hW t)
  · simp [columnStageDictionary,hi]

/-- Explicit (not yet optimized) cost for the column alphabet and for
the parent/address choices in every clipping stage. -/
noncomputable def rootedColumnWeight (u : ℝ) (d : Fin n → ℝ)
    (K D : ℕ) (t : Fin n) : ℝ :=
  max (Real.log (max 1 (d t * (1+2/u^4))))
      (Real.log (2*(1+(K:ℝ)*((D:ℝ)+1))))

/-- The actual recursive column dictionary satisfies unit rooted mass
at an explicit cost derived from the stage bounds. -/
theorem rooted_column_list_dictionary_mass
    (L : Fin n → ColumnLayer M) (S : Finset (Fin M)) (hn : 0 < n)
    (u h : ℝ) (d : Fin n → ℝ) (N : Fin n → ℕ) (D : ℕ)
    (hL : ∀ t, (L t).Valid u (d t)) (hS : ∀ t, S ⊆ (L t).labels)
    (i : Fin M) :
    let K := ∑ t, N t
    let theta := fun k : ℕ => (2:ℝ)^k*(h/2^(n+1))
    let W := rootedColumnWeight u d K (K*D)
    ∑ r ∈ rootedLayerDictionary (columnStageDictionary L S hn) theta K (K*D) n i,
      Real.exp (-layerCost (rootedLayerWeight W n) r.2) ≤ 1 := by
  intro K theta W
  have hcharge : ∀ j, Real.log (2*(1+(K:ℝ)*(((K*D:ℕ):ℝ)+1))) ≤ W j :=
    fun j => le_max_right _ _
  have halphabet : ∀ t, d t * (1+2/u^4) ≤ Real.exp (W t) := by
    intro t
    refine (le_max_right (1:ℝ) (d t*(1+2/u^4))).trans ?_
    have hp : 0 < max 1 (d t*(1+2/u^4)) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  exact rooted_layer_dictionary_mass _ _ _ _ W hcharge
    (column_stage_dictionary_mass L S hn u d W hL hS halphabet)
    (column_stage_dictionary_nonzero L S hn) n i

#print axioms column_stage_dictionary_nonzero
#print axioms column_stage_dictionary_mass
#print axioms rooted_column_list_dictionary_mass

end PTHeight


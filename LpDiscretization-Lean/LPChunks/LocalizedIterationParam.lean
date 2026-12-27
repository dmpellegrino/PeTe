import LPChunks.LocalizedStageParam
import LPChunks.PairedColumnData

namespace PTHeight
open scoped BigOperators RealInnerProductSpace
variable {M J d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The construction at depth n is independent of the tests. Zero padding
keeps all anchor indices in the original finite type. -/
theorem localized_iteration_param (H : AnalyticStageContract M d) (a : Fin M → E) (s q R : ℕ → ℝ) (u ω : ℝ)
    (hM : 0 < M) (hJ : 0 < J) (hu : 0 < u) (hw : 0 < ω) (hw1 : ω ≤ 1/2)
    (ha : ∀ i, ‖a i‖ ≤ s 0) (n : ℕ)
    (hs : ∀ t < n, u ≤ s t ∧ s t ≤ 1 ∧ Real.sqrt 3*s t/(J:ℝ) ≤ s (t+1))
    (hq : ∀ t < n, 2 ≤ q t ∧ q (t+1) = 2*(8*q t*(J:ℝ)))
    (hR : ∀ t < n, 1 ≤ R t ∧ R (t+1) = 4*stageBudget J ω u (s t) (R t)/u) :
    ∃ (I : Finset (Fin M)) (L : ℕ → ColumnLayer M) (D : Fin M → E),
      (1-(n:ℝ)*ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ t < n, I ⊆ (L t).labels ∧ (L t).Valid u
        (1+(stageBudget J ω u (s t) (R t)/u^2)^(8*q t*(J:ℝ)))) ∧
      (∀ i, ‖D i‖ ≤ s n) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^(q 0)) ≤ (R 0)^(q 0) →
        ∃ (c : ℕ → ColumnList M) (v : E),
          (∀ t < n, (c t).Valid (L t) ((s t)^2/u^2)) ∧ ‖v‖ ≤ 1 ∧
          (∑ i, |⟪D i,v⟫|^(q n)) ≤ (R n)^(q n) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ t ∈ Finset.range n, (c t).eval (L t) j)-⟪D j,v⟫| ≤ 5*n*u := by
  classical
  induction n with
  | zero =>
    refine ⟨Finset.univ,fun _ => ⟨∅,∅,fun _ => ∅,fun _ _ => 0⟩,a,by simp,
      fun t ht => by omega,ha,?_⟩
    intro y hy htest
    exact ⟨fun _ => ⟨0,Fin.elim0,Fin.elim0⟩,y,fun t ht => by omega,hy,htest,by simp⟩
  | succ n ih =>
    obtain ⟨I,L,D,hI,hL,hD,hprev⟩ := ih (fun t ht => hs t (by omega))
      (fun t ht => hq t (by omega)) (fun t ht => hR t (by omega))
    obtain ⟨hus,hs1,hnext⟩ := hs n (by omega)
    obtain ⟨hq2,hqnext⟩ := hq n (by omega)
    obtain ⟨hr1,hrnext⟩ := hR n (by omega)
    obtain ⟨Q,S,N,C,F,hQ,hS,hN,hsym,hzero,hF,hstep⟩ :=
      localized_stage_param H D (s n) hD hM hJ (q n) (R n) u ω hq2 hr1 hu hus hs1 hw hw1
    let A : ColumnLayer M := ⟨Q,S,N,C⟩
    let L' := fun t => if t = n then A else L t
    let D' := fun i => if i ∈ S then F i else 0
    refine ⟨I ∩ S,L',D',?_,?_,?_,?_⟩
    · have hcard : ((I ∪ S).card:ℝ) + ((I ∩ S).card:ℝ) = (I.card:ℝ)+(S.card:ℝ) := by
        exact_mod_cast Finset.card_union_add_card_inter I S
      have hM' : ((I ∪ S).card:ℝ) ≤ (M:ℝ) := by
        exact_mod_cast (show (I ∪ S).card ≤ M by simpa using Finset.card_le_univ (I ∪ S))
      push_cast
      linarith
    · intro t ht
      by_cases h : t = n
      · subst t
        rw [show L' n = A from if_pos rfl]
        exact ⟨Finset.inter_subset_right, hQ,hN,hsym,hzero⟩
      rw [show L' t = L t from if_neg h]
      exact ⟨Finset.inter_subset_left.trans (hL t (by omega)).1,(hL t (by omega)).2⟩
    · intro i
      unfold D'
      split
      · exact (hF i).trans hnext
      · rw [norm_zero]
        exact (norm_nonneg (F i)).trans ((hF i).trans hnext)
    intro y hy htest
    obtain ⟨c,v,hc,hv,hm,he⟩ := hprev y hy htest
    obtain ⟨k,i,b,w,hi,hk,hb,hw',hm',he'⟩ := hstep v hv hm
    let z : ColumnList M := ⟨k,i,b⟩
    let c' := fun t => if t = n then z else c t
    refine ⟨c',w,?_,hw',?_,?_⟩
    · intro t ht
      by_cases h : t = n
      · subst t
        simp only [c',L',if_pos rfl]
        exact ⟨hi,hk,hb⟩
      simp only [c',L',if_neg h]
      exact hc t (by omega)
    · rw [hqnext,hrnext]
      have hh (j) : ⟪D' j,w⟫ = if j ∈ S then ⟪F j,w⟫ else 0 := by
        by_cases hj : j ∈ S <;> simp [D',hj]
      simp_rw [hh]
      exact hm'
    intro j hj
    obtain ⟨hj1,hj2⟩ := Finset.mem_inter.mp hj
    have hsum : (∑ t ∈ Finset.range n, (c' t).eval (L' t) j) =
        ∑ t ∈ Finset.range n, (c t).eval (L t) j := by
      apply Finset.sum_congr rfl
      intro t ht
      have h := (Finset.mem_range.mp ht).ne
      simp only [c',L',if_neg h]
    rw [Finset.sum_range_succ,hsum,show c' n = z from if_pos rfl,
      show L' n = A from if_pos rfl,show D' j = F j from if_pos hj2]
    have hstep' : |⟪D j,v⟫ - z.eval A j - ⟪F j,w⟫| ≤ 5*u := he' j hj2
    rw [show ⟪a j,y⟫ - ((∑ t ∈ Finset.range n, (c t).eval (L t) j) + z.eval A j) - ⟪F j,w⟫ =
      (⟪a j,y⟫ - (∑ t ∈ Finset.range n, (c t).eval (L t) j) - ⟪D j,v⟫) +
      (⟪D j,v⟫ - z.eval A j - ⟪F j,w⟫) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (he j hj1) hstep').trans_eq (by push_cast; ring))

#print axioms localized_iteration_param
end PTHeight


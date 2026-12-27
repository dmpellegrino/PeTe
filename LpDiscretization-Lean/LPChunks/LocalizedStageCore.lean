import LPChunks.ColumnAlphabet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PTHeight
open scoped BigOperators RealInnerProductSpace
variable {M d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The finite rounding and clipping of a single interlaced stage,
separated from the analytic construction of its input data. -/
theorem localized_stage_from_data (a : Fin M → E) (s q R u ω r P radius : ℝ)
    (hu : 0 < u) (hus : u ≤ s) (hs1 : s ≤ 1)
    (I : Finset (Fin M)) (B : Fin M → Fin M → ℝ) (D : Fin M → E)
    (hI : (1-ω)*(M:ℝ) ≤ (I.card:ℝ))
    (hsym : ∀ i j, B i j = B j i) (hB : ∀ i j, |B i j| ≤ s^2)
    (hD : ∀ i, ‖D i‖ ≤ radius)
    (hnear : ∀ i ∈ I, ((insert i (I.filter (fun j => u^2 ≤ |B i j|))).card:ℝ) ≤ 1+(P/u^2)^r)
    (hlist : ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
      ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (v : E),
        (∀ k, i k ∈ I) ∧ (n:ℝ) ≤ s^2/u^2 ∧
        (∑ k ∈ Finset.range n, |c k|) ≤ 1/u ∧ ‖v‖ ≤ 1 ∧
        (∑ j, |if j ∈ I then ⟪D j,v⟫ else 0|^(2*r)) ≤ (4*P/u)^(2*r) ∧
        ∀ j ∈ I, |⟪a j,y⟫-(∑ k ∈ Finset.range n, c k*B j (i k))-⟪D j,v⟫| ≤ 5*u/2) :
    ∃ (Q : Finset ℝ) (I : Finset (Fin M)) (N : Fin M → Finset (Fin M))
      (C : Fin M → Fin M → ℝ) (D : Fin M → E),
      (Q.card:ℝ) ≤ 1+2/u^4 ∧ (1-ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ i ∈ I, i ∈ N i ∧ N i ⊆ I ∧ ((N i).card:ℝ) ≤ 1+(P/u^2)^r) ∧
      (∀ i ∈ I, ∀ j ∈ I, (j ∈ N i ↔ i ∈ N j)) ∧
      (∀ i ∈ I, ∀ j ∈ I, j ∉ N i → C j i = 0) ∧
      (∀ i, ‖D i‖ ≤ radius) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
        ∃ (n : ℕ) (i : Fin n → Fin M) (c : Fin n → ℝ) (v : E),
          (∀ k, i k ∈ I) ∧ (n:ℝ) ≤ s^2/u^2 ∧ (∀ k, c k ∈ Q) ∧ ‖v‖ ≤ 1 ∧
          (∑ j, |if j ∈ I then ⟪D j,v⟫ else 0|^(2*r)) ≤ (4*P/u)^(2*r) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ k, c k*C j (i k))-⟪D j,v⟫| ≤ 5*u := by
  classical
  obtain ⟨Q,hsize,hQ⟩ := column_alphabet u hu
  let N := fun i => insert i (I.filter (fun j => u^2 ≤ |B i j|))
  let C := fun j i => if u^2 ≤ |B j i| then B j i else 0
  refine ⟨Q,I,N,C,D,hsize,hI,?_,?_,?_,hD,?_⟩
  · intro i hi
    exact ⟨Finset.mem_insert_self _ _,Finset.insert_subset hi (Finset.filter_subset _ _),
      hnear i hi⟩
  · intro i hi j hj
    simp only [N,Finset.mem_insert,Finset.mem_filter,hi,hj,true_and,hsym i j,eq_comm (a := j)]
  · intro i _ j hj h
    apply if_neg
    intro hh
    exact h (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj,by rwa [hsym]⟩))
  intro y hy htest
  obtain ⟨n,i,c,v,hi,hn,hc,hv,hm,he⟩ := hlist y hy htest
  rw [← Fin.sum_univ_eq_sum_range] at hc
  obtain ⟨b,hb,herr⟩ := rounded_columns u s hu (hu.le.trans hus) hs1 Q hQ B hB
    (fun k : Fin n => i k.val) (fun k => c k.val) hn hc
  refine ⟨n,fun k => i k.val,b,v,fun k => hi _,hn,hb,hv,hm,?_⟩
  intro j hj
  have h := he j hj
  rw [← Fin.sum_univ_eq_sum_range,sub_right_comm] at h
  rw [sub_right_comm]
  exact herr j _ h

#print axioms localized_stage_from_data
end PTHeight


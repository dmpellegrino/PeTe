import LPChunks.LocalizedStageCore
import LPChunks.AnalyticStageContract
import Mathlib.Tactic.GCongr

namespace PTHeight
open scoped BigOperators RealInnerProductSpace
variable {M J d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem stage_closed_neighborhood {M : ℕ} (I : Finset (Fin M)) (i : Fin M)
    (B : Fin M → Fin M → ℝ) (r P b : ℝ) (hr : 0 ≤ r) (hP : 0 ≤ P) (hb : 0 < b)
    (hrow : (∑ j, |if j ∈ I then B i j else 0|^r) ≤ P^r) :
    ((insert i (I.filter (fun j => b ≤ |B i j|))).card : ℝ) ≤ 1+(P/b)^r := by
  let S := I.filter (fun j => b ≤ |B i j|)
  have hc : (S.card:ℝ) ≤ (P/b)^r := by
    rw [Real.div_rpow hP hb.le,le_div_iff₀ (Real.rpow_pos_of_pos hb _)]
    calc
      _ = ∑ _j ∈ S, b^r := by simp
      _ ≤ ∑ j ∈ S, |if j ∈ I then B i j else 0|^r := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hj1,hj2⟩ := Finset.mem_filter.mp hj
        rw [if_pos hj1]
        exact Real.rpow_le_rpow hb.le hj2 hr
      _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans hrow
  have h : ((insert i S).card:ℝ) ≤ (S.card:ℝ)+1 := by
    exact_mod_cast Finset.card_insert_le i S
  exact h.trans (by linarith)

theorem localized_stage_param (H : AnalyticStageContract M d) (a : Fin M → E) (s : ℝ) (ha : ∀ i, ‖a i‖ ≤ s)
    (hM : 0 < M) (hJ : 0 < J) (q R u ω : ℝ) (hq : 2 ≤ q) (hR : 1 ≤ R)
    (hu : 0 < u) (hus : u ≤ s) (hs1 : s ≤ 1) (hw : 0 < ω) (hw1 : ω ≤ 1/2) :
    let L := max 2 (s^2/(4*u))
    let r := 8*q*(J:ℝ)
    let P := 40*(J:ℝ)*ω^(-2:ℝ)*(2^(2*J-1)*L)*R
    ∃ (Q : Finset ℝ) (I : Finset (Fin M)) (N : Fin M → Finset (Fin M))
      (C : Fin M → Fin M → ℝ) (D : Fin M → E),
      (Q.card:ℝ) ≤ 1+2/u^4 ∧ (1-ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ i ∈ I, i ∈ N i ∧ N i ⊆ I ∧ ((N i).card:ℝ) ≤ 1+(P/u^2)^r) ∧
      (∀ i ∈ I, ∀ j ∈ I, (j ∈ N i ↔ i ∈ N j)) ∧
      (∀ i ∈ I, ∀ j ∈ I, j ∉ N i → C j i = 0) ∧
      (∀ i, ‖D i‖ ≤ Real.sqrt 3*s/(J:ℝ)) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
        ∃ (n : ℕ) (i : Fin n → Fin M) (c : Fin n → ℝ) (v : E),
          (∀ k, i k ∈ I) ∧ (n:ℝ) ≤ s^2/u^2 ∧ (∀ k, c k ∈ Q) ∧ ‖v‖ ≤ 1 ∧
          (∑ j, |if j ∈ I then ⟪D j,v⟫ else 0|^(2*r)) ≤ (4*P/u)^(2*r) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ k, c k*C j (i k))-⟪D j,v⟫| ≤ 5*u := by
  classical
  intro L r P
  obtain ⟨I,B,D,hI,hsym,hB,hD,hrow,hlist⟩ :=
    H J a s ha hM hJ q R u ω hq hR hu hus hs1 hw hw1
  have hL : 0 < L := lt_max_of_lt_left (by norm_num)
  have hR0 : 0 < R := by linarith
  have hq0 : 0 < q := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hp : 0 ≤ P := by unfold P; positivity
  refine localized_stage_from_data a s q R u ω r P (Real.sqrt 3*s/(J:ℝ))
    hu hus hs1 I B D hI hsym hB hD ?_ ?_
  · intro i hi
    exact stage_closed_neighborhood I i B r P _ hr hp
      (by positivity) (hrow i hi)
  · intro y hy htest
    obtain ⟨n,i,c,v,hi,hn,_,hc,hv,hm,he⟩ := hlist y hy htest
    exact ⟨n,i,c,v,hi,hn,hc,hv,hm,he⟩

#print axioms stage_closed_neighborhood
#print axioms localized_stage_param
end PTHeight


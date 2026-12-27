import LPChunks.PairedColumnData
import LPChunks.Graphs

open scoped BigOperators

namespace PTHeight
open PTGraphs Finset

variable {M : ℕ}

/-- The union of the actual occurrence neighbourhoods of one list.
Repeated anchors are counted by their separate occurrences. -/
noncomputable def columnEnvelope (L : ColumnLayer M) (c : ColumnList M) :
    Finset (Fin M) := by
  classical
  exact univ.biUnion (fun k : Fin c.n => L.near (c.anchor k))

theorem column_envelope_card (L : ColumnLayer M) (c : ColumnList M)
    (u : ℝ) (K D : ℕ) (hL : L.Valid u (D:ℝ))
    (hc : c.Valid L (K:ℝ)) :
    (columnEnvelope L c).card ≤ K*D := by
  classical
  have hd : ∀ k ∈ (univ : Finset (Fin c.n)), (L.near (c.anchor k)).card ≤ D := by
    intro k _
    have h := (hL.2.1 (c.anchor k) (hc.1 k)).2.2
    exact_mod_cast h
  have hk : c.n ≤ K := by exact_mod_cast hc.2.1
  unfold columnEnvelope
  calc
    _ ≤ (univ : Finset (Fin c.n)).card * D :=
      neighborhood_union_bound univ (fun k => L.near (c.anchor k)) D hd
    _ = c.n * D := by simp
    _ ≤ K*D := Nat.mul_le_mul_right D hk

theorem column_eval_zero_outside_envelope (L : ColumnLayer M) (c : ColumnList M)
    (u D K : ℝ) (hL : L.Valid u D) (hc : c.Valid L K)
    (i : Fin M) (hi : i ∈ L.labels) (hout : i ∉ columnEnvelope L c) :
    c.eval L i = 0 := by
  classical
  unfold ColumnList.eval
  apply sum_eq_zero
  intro k _
  have hn : i ∉ L.near (c.anchor k) := by
    intro h
    apply hout
    unfold columnEnvelope
    exact mem_biUnion.mpr ⟨k,mem_univ _,h⟩
  rw [hL.2.2.2 (c.anchor k) (hc.1 k) i hi hn, mul_zero]

noncomputable def stageRetainedSupport (F : ℕ → Fin M → ℝ)
    (e : ℝ) (k : ℕ) : Finset (Fin M) := by
  classical
  exact univ.filter (fun i => accumulated F (fun r => (2:ℝ)^r*e) (k+1) i ≠ 0)

/-- Retained-support bound (Section 4, eq:retained), with the actual
rounded column lists rather than a global degree cap. At reverse
stage k only layers not yet processed enter the neighbourhood term.
This is the support estimate needed for charging intersection addresses
at the correct layer in the rooted entropy recursion. -/
theorem column_retained_stage_cap (L : ℕ → ColumnLayer M)
    (c : ℕ → ColumnList M) (S : Finset (Fin M)) (z : Fin M → ℝ)
    (K D : ℕ → ℕ) (m k : ℕ) (hk : k < m) (u p e W : ℝ)
    (hp : 0 < p) (he : 0 < e)
    (hL : ∀ t < m, (L t).Valid u (D t:ℝ))
    (hc : ∀ t < m, (c t).Valid (L t) (K t:ℝ))
    (hS : ∀ t < m, S ⊆ (L t).labels)
    (hmoment : (∑ i, |if i ∈ S then z i else 0|^p) ≤ W)
    (hlist : ∀ i ∈ S, |z i - ∑ t ∈ range m, (c t).eval (L t) i| ≤ e/2) :
    let idx := fun r : ℕ => m-1-r
    let F := fun r i => if i ∈ S then (c (idx r)).eval (L (idx r)) i else 0
    ((stageRetainedSupport F e k).card:ℝ) ≤
      W / ((e/2)^p) +
        ∑ r ∈ (range m).filter (fun r => k+1 ≤ r),
          (K (idx r):ℝ)*(D (idx r):ℝ) := by
  classical
  intro idx F
  let A := (range m).filter (fun r => k+1 ≤ r)
  let U := fun r => columnEnvelope (L (idx r)) (c (idx r))
  let z' := fun i => if i ∈ S then z i else 0
  have hidx (r : ℕ) (hr : r < m) : idx r < m := by
    dsimp [idx]
    omega
  have hsum (i : Fin M) : |z' i - ∑ r ∈ range m, F r i| ≤ e/2 := by
    by_cases hi : i ∈ S
    · simp only [z',F,if_pos hi,idx]
      rw [sum_range_reflect (fun t => (c t).eval (L t) i)]
      exact hlist i hi
    · simp only [z',F,if_neg hi,sum_const_zero,sub_zero,abs_zero]
      positivity
  have hU : ∀ i ∉ A.biUnion U, ∀ r, k+1 ≤ r → r < m → F r i = 0 := by
    intro i hui r hr hrm
    have hrA : r ∈ A := mem_filter.mpr ⟨mem_range.mpr hrm,hr⟩
    have hu : i ∉ U r := fun h => hui (mem_biUnion.mpr ⟨r,hrA,h⟩)
    by_cases hiS : i ∈ S
    · simp only [F,if_pos hiS]
      exact column_eval_zero_outside_envelope (L (idx r)) (c (idx r))
        u (D (idx r):ℝ) (K (idx r):ℝ)
        (hL _ (hidx r hrm)) (hc _ (hidx r hrm))
        (i) (hS _ (hidx r hrm) hiS) hu
    · simp [F,hiS]
  have hret : ∀ i ∈ stageRetainedSupport F e k,
      accumulated F (fun r => (2:ℝ)^r*e) (k+1) i ≠ 0 := by
    intro i hi
    unfold stageRetainedSupport at hi
    exact (mem_filter.mp hi).2
  have hdeg : ∀ r ∈ A, (U r).card ≤ K (idx r)*D (idx r) := by
    intro r hr
    have hrm : r < m := mem_range.mp (mem_filter.mp hr).1
    exact column_envelope_card _ _ u _ _ (hL _ (hidx r hrm)) (hc _ (hidx r hrm))
  exact retained_support_degree_bound F z' m k (by omega) p e W hp he
    (stageRetainedSupport F e k) A U (K ∘ idx) (D ∘ idx)
    hmoment hsum hU hret hdeg

#print axioms column_envelope_card
#print axioms column_eval_zero_outside_envelope
#print axioms column_retained_stage_cap

end PTHeight


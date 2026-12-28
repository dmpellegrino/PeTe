import FarmerJohnson.CountableLInfExtension
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.SpecificLimits.Basic
open scoped BigOperators NNReal Topology
open Filter
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

theorem shrinking_union_compact (o : X) (A : ℕ → Set X)
    (hA : ∀ j, (A j).Finite) (ho : ∀ j, o ∈ A j)
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ j x, x ∈ A j → dist x o ≤ r j) :
    IsCompact (⋃ j, A j) ∧ (⋃ j, A j).Countable := by
  refine ⟨?_, Set.countable_iUnion (fun j => (hA j).countable)⟩
  apply isCompact_of_finite_subcover
  intro ι U hU hcov
  have ho' : o ∈ ⋃ j, A j := Set.mem_iUnion.2 ⟨0,ho 0⟩
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.1 (hcov ho')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU i0) o hi0
  have hev : ∀ᶠ j in atTop, r j < ε := (tendsto_order.1 hr).2 ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  let S : Set X := ⋃ j : Fin N, A j
  have hS : S.Finite := Set.finite_iUnion (fun j : Fin N => hA j)
  have hScov : S ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hx
    exact hcov (Set.mem_iUnion.2 ⟨j.val,hj⟩)
  obtain ⟨t,ht⟩ := hS.isCompact.elim_finite_subcover U hU hScov
  classical
  refine ⟨insert i0 t,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.1 hx
  by_cases hjs : j < N
  · have hxs : x ∈ S := Set.mem_iUnion.2 ⟨⟨j,hjs⟩,hj⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 (ht hxs)
    obtain ⟨hit,hiu⟩ := Set.mem_iUnion.1 hi
    exact Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨Finset.mem_insert_of_mem hit,hiu⟩⟩
  · have hxb : x ∈ Metric.ball o ε := (h j x hj).trans_lt (hN j (le_of_not_gt hjs))
    exact Set.mem_iUnion.2 ⟨i0,Set.mem_iUnion.2 ⟨Finset.mem_insert_self _ _,hball hxb⟩⟩

theorem no_extension_of_unbounded_blocks
    {A B : ℕ → Type*} [∀ j, PseudoMetricSpace (A j)]
    [∀ j, PseudoMetricSpace (B j)] (S : Set X) (T : S → Y)
    (s : ∀ j, Set (A j)) (f : ∀ j, s j → B j)
    (I : ∀ j, A j → X) (P : ∀ j, Y → B j)
    (hI : ∀ j, LipschitzWith 1 (I j)) (hP : ∀ j, LipschitzWith 1 (P j))
    (hm : ∀ j (a : s j), I j a ∈ S)
    (hf : ∀ j (a : s j), P j (T ⟨I j a, hm j a⟩) = f j a)
    (hbad : ∀ K : ℝ≥0, ∃ j, ¬ ∃ F : A j → B j,
      LipschitzWith K F ∧ ∀ a : s j, F a = f j a) :
    ¬ ∃ F : X → Y, ∃ K : ℝ≥0, LipschitzWith K F ∧ ∀ a : S, F a = T a := by
  rintro ⟨F,K,hF,he⟩
  obtain ⟨j,hj⟩ := hbad K
  apply hj
  refine ⟨P j ∘ F ∘ I j,?_,?_⟩
  · simpa using (hP j).comp (hF.comp (hI j))
  · intro a
    change P j (F (I j a)) = f j a
    rw [he ⟨I j a,hm j a⟩]
    exact hf j a
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.shrinking_union_compact
#print axioms FarmerJohnson.IntegralBlock.no_extension_of_unbounded_blocks

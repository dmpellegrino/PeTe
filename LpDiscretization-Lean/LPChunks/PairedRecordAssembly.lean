import LPChunks.GraphComponents

open scoped BigOperators

namespace PTGraphs

/-- A common partition for two families produces genuine paired
records. In particular, the differences are disjoint even if the
two families separately have different connected components. -/
theorem paired_partition_clip {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I)
    (P Q : V → I → ℝ) (theta phi : ℝ)
    (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0)
    (hQ : ∀ v ∈ S, ∀ i ∉ U v, Q v i = 0) :
    (∀ C ∈ supportPartition S U, ∀ D ∈ supportPartition S U,
      ∀ i, clippedRecord P theta C i - clippedRecord Q phi C i ≠ 0 →
        clippedRecord P theta D i - clippedRecord Q phi D i ≠ 0 →
        C = D) ∧
    (∀ i, (∑ C ∈ supportPartition S U,
        (clippedRecord P theta C i - clippedRecord Q phi C i)) =
      clip theta (∑ v ∈ S, P v i) - clip phi (∑ v ∈ S, Q v i)) := by
  classical
  have hsub (C : Finset V) (hC : C ∈ supportPartition S U) : C ⊆ S := by
    intro v hv
    have hu : v ∈ (supportPartition S U).biUnion id :=
      Finset.mem_biUnion.mpr ⟨C,hC,hv⟩
    rw [support_partition_cover S U] at hu
    exact hu
  have hsupport (C : Finset V) (hC : C ∈ supportPartition S U)
      (i : I) (hne : clippedRecord P theta C i - clippedRecord Q phi C i ≠ 0) :
      i ∈ C.biUnion U := by
    by_contra hn
    have hp := clipped_record_zero_outside U P theta C i hn
      (fun v hv => hP v (hsub C hC hv))
    have hq := clipped_record_zero_outside U Q phi C i hn
      (fun v hv => hQ v (hsub C hC hv))
    exact hne (by rw [hp,hq,sub_zero])
  constructor
  · intro C hC D hD i hi hj
    by_contra hn
    exact (Finset.disjoint_left.mp
      (support_partition_addresses_disjoint S U C D hC hD hn))
      (hsupport C hC i hi) (hsupport D hD i hj)
  · intro i
    rw [Finset.sum_sub_distrib,
      (support_partition_clip_step S U P theta hP).2 i,
      (support_partition_clip_step S U Q phi hQ).2 i]

#print axioms paired_partition_clip

/-- At a coordinate where a disjoint record is nonzero it equals
the full sum. This transfers a global pointwise amplitude bound
to each individual record, without multiplying by their count. -/
theorem disjoint_record_eq_sum {C I : Type*} [DecidableEq C]
    (S : Finset C) (b : C → I → ℝ)
    (hd : ∀ c ∈ S, ∀ d ∈ S, ∀ i,
      b c i ≠ 0 → b d i ≠ 0 → c = d)
    (c : C) (hc : c ∈ S) (i : I) (hi : b c i ≠ 0) :
    b c i = ∑ d ∈ S, b d i := by
  classical
  symm
  apply Finset.sum_eq_single c
  · intro d hdS hdc
    by_contra hn
    exact hdc (hd d hdS c hc i hn hi)
  · intro hn
    exact (hn hc).elim

/-- Pointwise amplitude bounds on the full difference are inherited
by the actual paired records. -/
theorem paired_partition_amplitude {V I : Type*}
    [DecidableEq V] [DecidableEq I]
    (S : Finset V) (U : V → Finset I)
    (P Q : V → I → ℝ) (theta phi A : ℝ)
    (hA : 0 ≤ A)
    (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0)
    (hQ : ∀ v ∈ S, ∀ i ∉ U v, Q v i = 0)
    (hb : ∀ i, |clip theta (∑ v ∈ S, P v i) -
        clip phi (∑ v ∈ S, Q v i)| ≤ A) :
    ∀ C ∈ supportPartition S U, ∀ i,
      |clippedRecord P theta C i - clippedRecord Q phi C i| ≤ A := by
  classical
  obtain ⟨hd,hs⟩ := paired_partition_clip S U P Q theta phi hP hQ
  intro C hC i
  by_cases hz : clippedRecord P theta C i - clippedRecord Q phi C i = 0
  · simpa only [hz, abs_zero] using hA
  · have he := disjoint_record_eq_sum (supportPartition S U)
      (fun D j => clippedRecord P theta D j - clippedRecord Q phi D j)
      hd C hC i hz
    change clippedRecord P theta C i - clippedRecord Q phi C i =
      ∑ D ∈ supportPartition S U,
        (clippedRecord P theta D i - clippedRecord Q phi D i) at he
    rw [he, hs i]
    exact hb i

#print axioms disjoint_record_eq_sum
#print axioms paired_partition_amplitude

end PTGraphs


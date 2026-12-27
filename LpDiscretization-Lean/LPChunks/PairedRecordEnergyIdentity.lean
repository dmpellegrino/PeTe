import LPChunks.PairedRecordAssembly

open scoped BigOperators

namespace PTGraphs

/-- At each coordinate only one record can be nonzero. The squared
energy of the sum is therefore the sum of the squared energies. -/
theorem disjoint_record_energy_identity {C I : Type*}
    [DecidableEq C] [Fintype I]
    (A : Finset C) (b : C → I → ℝ) (g : I → ℝ)
    (hd : ∀ r ∈ A, ∀ s ∈ A, ∀ i, b r i ≠ 0 → b s i ≠ 0 → r = s)
    (hg : ∀ i, (∑ r ∈ A, b r i) = g i) :
    (∑ r ∈ A, ∑ i, (b r i)^2) = ∑ i, (g i)^2 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hex : ∃ r ∈ A, b r i ≠ 0
  · obtain ⟨r,hr,hn⟩ := hex
    have he := disjoint_record_eq_sum A b hd r hr i hn
    rw [hg i] at he
    calc
      _ = (b r i)^2 := by
        apply Finset.sum_eq_single_of_mem r hr
        intro s hs hsr
        have hz : b s i = 0 := by
          by_contra h
          exact hsr (hd s hs r hr i h hn)
        simp [hz]
      _ = _ := by rw [he]
  · have hz : ∀ r ∈ A, b r i = 0 := by
      intro r hr
      by_contra hn
      exact hex ⟨r,hr,hn⟩
    have hg0 : g i = 0 := by
      rw [← hg i]
      exact Finset.sum_eq_zero hz
    calc
      (∑ r ∈ A, (b r i)^2) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        simp [hz r hr]
      _ = (g i)^2 := by simp [hg0]

/-- Apply the identity to the differences on the common partition
of two clipped families, with separation and reconstruction supplied
by the partition itself. -/
theorem paired_partition_energy_identity {V I : Type*}
    [DecidableEq V] [DecidableEq I] [Fintype I]
    (S : Finset V) (U : V → Finset I)
    (P Q : V → I → ℝ) (theta phi : ℝ)
    (hP : ∀ v ∈ S, ∀ i ∉ U v, P v i = 0)
    (hQ : ∀ v ∈ S, ∀ i ∉ U v, Q v i = 0) :
    (∑ C ∈ supportPartition S U, ∑ i,
      (clippedRecord P theta C i - clippedRecord Q phi C i)^2) =
    ∑ i, (clip theta (∑ v ∈ S, P v i) -
      clip phi (∑ v ∈ S, Q v i))^2 := by
  classical
  obtain ⟨hd,hs⟩ := paired_partition_clip S U P Q theta phi hP hQ
  exact disjoint_record_energy_identity (supportPartition S U)
    (fun C i => clippedRecord P theta C i - clippedRecord Q phi C i)
    (fun i => clip theta (∑ v ∈ S, P v i) -
      clip phi (∑ v ∈ S, Q v i)) hd hs

#print axioms disjoint_record_energy_identity
#print axioms paired_partition_energy_identity

end PTGraphs


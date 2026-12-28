import FarmerJohnson.LpTwoBidual

/-! Countable ℓ₂ sums of real finite-dimensional components are separable.
A dense countable set is assembled from dense sequences in the finitely
supported blocks and the canonical convergence of finite truncations. -/
open scoped BigOperators ENNReal Topology
open Filter Set TopologicalSpace
namespace FarmerJohnson.Bidual
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem finiteDimensional_separable : SeparableSpace V := by
  let e := (Module.finBasis ℝ V).equivFunL
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

variable {J : Type*} [Countable J] (E : J → Type*)
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, FiniteDimensional ℝ (E j)]

def finiteInsert (s : Finset J) (a : ∀ j : s, E j.val) : L2Sum E := by
  classical
  exact ∑ j : s, lp.single 2 j.val (a j)

omit [Countable J] [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)] in
theorem finiteInsert_continuous (s : Finset J) : Continuous (finiteInsert E s) := by
  classical
  unfold finiteInsert
  apply continuous_finset_sum
  intro j _
  exact (lp.isometry_single (E:=E) (p:=2) j.val).continuous.comp (continuous_apply j)

theorem lpTwo_separable : SeparableSpace (L2Sum E) := by
  classical
  letI (j : J) : SeparableSpace (E j) := finiteDimensional_separable
  let u (s : Finset J) : ℕ → ∀ j : s, E j.val := denseSeq _
  have hu (s : Finset J) : DenseRange (u s) := denseRange_denseSeq _
  let D (s : Finset J) : Set (L2Sum E) := Set.range (finiteInsert E s ∘ u s)
  let U : Set (L2Sum E) := ⋃ s : Finset J, D s
  have hc : U.Countable := Set.countable_iUnion (fun s => Set.countable_range _)
  have hd : Dense U := by
    intro x
    have ht := lp.hasSum_single (p:=2) (by norm_num : (2:ENNReal) ≠ ∞) x
    have H : x ∈ closure (closure U) := by
      apply mem_closure_of_tendsto ht
      apply Eventually.of_forall
      intro s
      have hD : finiteInsert E s (fun j => x j.val) ∈ closure (D s) := by
        have h := (finiteInsert_continuous E s).range_subset_closure_image_dense (hu s) (Set.mem_range_self (fun j : s => x j.val))
        simpa only [D, Set.range_comp] using h
      have hsub : D s ⊆ U := fun _ ha => Set.mem_iUnion.mpr ⟨s,ha⟩
      have h := closure_mono hsub hD
      have hsum : (∑ j : s, lp.single 2 j.val (x j.val)) = ∑ j ∈ s, lp.single 2 j (x j) :=
        Finset.sum_attach s (fun j => lp.single 2 j (x j))
      change (∑ j : s, lp.single 2 j.val (x j.val)) ∈ closure U at h
      rwa [hsum] at h
    simpa only [closure_closure] using H
  exact ⟨U,hc,hd⟩

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.finiteDimensional_separable
#print axioms FarmerJohnson.Bidual.finiteInsert_continuous
#print axioms FarmerJohnson.Bidual.lpTwo_separable

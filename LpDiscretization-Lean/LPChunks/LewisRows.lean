import LPChunks.LewisPosition

namespace PTLewis
open scoped RealInnerProductSpace

/-- The rank is the dimension of the span of the original labels. -/
noncomputable def rowRank {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : I → V →ₗ[ℝ] ℝ) := Module.finrank ℝ (Submodule.span ℝ (Set.range a))

theorem row_rank_le {I V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a : I → V →ₗ[ℝ] ℝ) :
    rowRank a ≤ Module.finrank ℝ V := by
  have h := (Submodule.span ℝ (Set.range a)).finrank_le
  exact h.trans_eq Subspace.dual_finrank_eq

/-- Representation on the spanning quotient, with no choice of
representatives for the original tests. -/
theorem lewis_rows {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a : I → V →ₗ[ℝ] ℝ) (p : ℝ)
    (hp : 2 < p) (hr : 0 < rowRank a) :
    ∃ b : I → EuclideanSpace ℝ (Fin (rowRank a)),
      0 < ∑ i, ‖b i‖^p ∧
      (∀ x : V, ∃ y, ∀ i, a i x = ⟪b i,y⟫) ∧
      ∀ y, (∑ i, |⟪b i,y⟫|^p) ≤
        (∑ i, ‖b i‖^p) / (rowRank a : ℝ)^(p/2) → ‖y‖ ≤ 1 := by
  classical
  let S := Submodule.span ℝ (Set.range a)
  let E := EuclideanSpace ℝ (Fin (rowRank a))
  have hdim : Module.finrank ℝ E = rowRank a := finrank_euclideanSpace_fin
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (hdim.symm ▸ hr)
  let b : I → S := fun i => ⟨a i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hb : Submodule.span ℝ (Set.range b) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype S)
    rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype]
    rfl
  let e : S ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ hdim.symm
  have hspan : Submodule.span ℝ (Set.range (e ∘ b)) = ⊤ := by
    rw [Set.range_comp,← LinearEquiv.coe_coe,← Submodule.map_span,hb,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  obtain ⟨T,hT,hB,_,hball⟩ := lewis_position (e ∘ b) p hp hspan
  let f := T.toLinearMap.equivOfDetNeZero (show T.det ≠ 0 from hT.symm ▸ one_ne_zero)
  let g := e.trans f
  have hg (i : I) : g (b i) = T ((e ∘ b) i) := by
    change f (e (b i)) = T.toLinearMap (e (b i))
    exact LinearEquiv.ofIsUnitDet_apply _ _
  refine ⟨fun i => T ((e ∘ b) i),hB,?_,?_⟩
  · intro x
    let l : E →ₗ[ℝ] ℝ :=
      { toFun := fun z => (g.symm z : V →ₗ[ℝ] ℝ) x
        map_add' := by intro z z'; simp
        map_smul' := by intro c z; simp }
    refine ⟨(InnerProductSpace.toDual ℝ E).symm l.toContinuousLinearMap,?_⟩
    intro i
    change a i x = ⟪T ((e ∘ b) i),(InnerProductSpace.toDual ℝ E).symm l.toContinuousLinearMap⟫
    rw [← hg,real_inner_comm,InnerProductSpace.toDual_symm_apply]
    change a i x = (g.symm (g (b i)) : V →ₗ[ℝ] ℝ) x
    rw [g.symm_apply_apply]
  · intro y hy
    apply hball y
    rw [hdim]
    exact hy

#print axioms row_rank_le
#print axioms lewis_rows

theorem row_rank_zero {I V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (a : I → V →ₗ[ℝ] ℝ) (hr : rowRank a = 0) :
    ∀ i, a i = 0 := by
  let S := Submodule.span ℝ (Set.range a)
  have hS : Subsingleton S := Module.finrank_zero_iff.mp hr
  intro i
  exact congrArg Subtype.val (hS.elim (⟨a i,Submodule.subset_span (Set.mem_range_self i)⟩ : S) 0)

#print axioms row_rank_zero
end PTLewis


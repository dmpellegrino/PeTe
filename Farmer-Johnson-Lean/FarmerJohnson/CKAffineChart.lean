import FarmerJohnson.CKRetraction

/-! A distinguished evaluation coordinate and affine isometric charts
used by the smooth gluing construction. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {ι : Type*} [Fintype ι]

/-- Add the evaluation point t* as an independent coordinate. -/
def augmentedPoints (s : ι ↪ K) (t : K) (ht : ∀ i, s i ≠ t) : Option ι ↪ K where
  toFun x := x.elim t s
  inj' := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (ht _ h.symm).elim
    · exact (ht _ h).elim
    · exact congrArg some (s.injective h)

def augmentedVector (c : ℝ) (z : ι → ℝ) : Option ι → ℝ := fun x => x.elim c z

omit [CompactSpace K] [T2Space K] [TopologicalSpace K] in
theorem augmentedVector_dist (c : ℝ) (z w : ι → ℝ) :
    dist (augmentedVector c z) (augmentedVector c w) = dist z w := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    cases i
    · simp [augmentedVector,dist_nonneg]
    · exact dist_le_pi_dist z w _
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist (augmentedVector c z) (augmentedVector c w) (some i)

/-- Actual affine chart J(z)=cψ*+Σzᵢψᵢ, as a translated linear map.
Its distinguished evaluation is c, and all other evaluations return z. -/
theorem exists_affine_isometric_chart (s : ι ↪ K) (t : K) (ht : ∀ i, s i ≠ t) (c : ℝ) :
    ∃ A : (ι → ℝ) →ₗ[ℝ] C(K,ℝ), ∃ f₀ : C(K,ℝ),
      Isometry (fun z => f₀ + A z) ∧
      (∀ z, (f₀ + A z) t = c) ∧
      ∀ z, evaluation s (f₀ + A z) = z := by
  let q := augmentedPoints s t ht
  obtain ⟨J,hJ,hP⟩ := exists_isometric_evaluation_section q
  let E : (ι → ℝ) →ₗ[ℝ] (Option ι → ℝ) := {
    toFun := augmentedVector 0
    map_add' := by intro z w; funext i; cases i <;> simp [augmentedVector]
    map_smul' := by intro r z; funext i; cases i <;> simp [augmentedVector] }
  let f₀ := J (augmentedVector c (fun _ => 0))
  let A := J.comp E
  have hA (z : ι → ℝ) : f₀ + A z = J (augmentedVector c z) := by
    change J _ + J _ = J _
    rw [← J.map_add]
    congr 1
    funext i
    cases i <;> simp [E,augmentedVector]
  refine ⟨A,f₀,isometry_iff_dist_eq.mpr ?_,?_,?_⟩
  · intro z w
    rw [hA,hA,hJ.dist_eq,augmentedVector_dist]
  · intro z
    rw [hA]
    exact congrFun (hP (augmentedVector c z)) none
  · intro z
    rw [hA]
    funext i
    exact congrFun (hP (augmentedVector c z)) (some i)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.augmentedVector_dist
#print axioms FarmerJohnson.CK.exists_affine_isometric_chart

import FarmerJohnson.CKGlueTheorem
import FarmerJohnson.CKCutoffPlacement

/-! Relatively compact range of the global C(K) gluing. The compact
scaled images of finitely many blocks cover the head, and the small
tail is uniformly captured by one ball at zero. -/
open scoped ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedSpace ℝ Y] in
theorem small_union_totallyBounded (S : ℕ → Set Y) (M : ℕ → ℝ)
    (hS : ∀ j, TotallyBounded (S j)) (hM : ∀ j y, y ∈ S j → ‖y‖ ≤ M j)
    (hlim : Tendsto M atTop (𝓝 0)) : TotallyBounded ({0} ∪ ⋃ j, S j) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  have hhead : TotallyBounded (⋃ j ∈ {j : ℕ | j < N}, S j) :=
    (totallyBounded_biUnion (Set.finite_lt_nat N)).mpr (fun j _ => hS j)
  obtain ⟨T,hT,hcover⟩ := Metric.totallyBounded_iff.mp hhead ε hε
  refine ⟨{0} ∪ T,(Set.finite_singleton _).union hT,?_⟩
  intro y hy
  have Hzero (hy : ‖y‖ < ε) : y ∈ ⋃ z ∈ ({0} ∪ T : Set Y), Metric.ball z ε := by
    refine Set.mem_iUnion.mpr ⟨0,Set.mem_iUnion.mpr ⟨Or.inl rfl,?_⟩⟩
    simpa only [Metric.mem_ball,dist_zero_right] using hy
  rcases hy with hy|hy
  · apply Hzero
    rw [Set.mem_singleton_iff.mp hy,norm_zero]
    exact hε
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    by_cases hjN : j < N
    · have hY : y ∈ ⋃ k ∈ {k : ℕ | k < N}, S k :=
        Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hjN,hj⟩⟩
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hcover hY)
      obtain ⟨hzT,hzy⟩ := Set.mem_iUnion.mp hz
      exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨Or.inr hzT,hzy⟩⟩
    · exact Hzero ((hM j y hj).trans_lt (hN j (le_of_not_gt hjN)))

def scaledCompactImage {A : Type*} (H : A → Y) : Set Y :=
  (fun xy : ℝ × Y => xy.1 • xy.2) '' (Set.Icc 0 1 ×ˢ closure (Set.range H))

theorem scaledCompactImage_compact {A : Type*} (H : A → Y)
    (hH : IsCompact (closure (Set.range H))) : IsCompact (scaledCompactImage H) :=
  (isCompact_Icc.prod hH).image (continuous_fst.smul continuous_snd)

theorem scaledCompactImage_norm_le {A : Type*} (H : A → Y) (M : ℝ)
    (hM : ∀ z, ‖H z‖ ≤ M) {y : Y} (hy : y ∈ scaledCompactImage H) : ‖y‖ ≤ M := by
  obtain ⟨⟨c,v⟩,⟨hc,hv⟩,rfl⟩ := hy
  have hclosed : IsClosed {x : Y | ‖x‖ ≤ M} := isClosed_le continuous_norm continuous_const
  have hv' : ‖v‖ ≤ M := closure_minimal (fun x hx => by
    obtain ⟨z,rfl⟩ := hx
    exact hM z) hclosed hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1]
  exact (mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _)).trans (by simpa using hv')

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable (t : K) (n : ℕ → ℕ) (s : ∀ j, Fin (n j) ↪ K)
variable (b : ℕ → NNReal) (θ : ℕ → ℝ → ℝ) (H : ∀ j, (Fin (n j) → ℝ) → Y)

omit [T2Space K] in
/-- Either the glued value is zero or it is in the scaled image of
one finite-dimensional block. -/
theorem ckGlueMap_range_subset (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hunit : ∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1) :
    Set.range (ckGlueMap t n s b θ H) ⊆ {0} ∪ ⋃ j, scaledCompactImage (H j) := by
  rintro y ⟨f,rfl⟩
  rcases glueMap_eventually_block_or_zero _ (ckGlueMap_locallyFinite t n s b θ H hloc)
    (ckGlueMap_disjoint t n s b θ H hdis) f with ⟨j,hj⟩|hz
  · right
    refine Set.mem_iUnion.mpr ⟨j,?_⟩
    exact ⟨(θ j (f t),H j (scaledEvaluation (s j) (b j) f)),
      ⟨hunit j (f t),subset_closure ⟨_,rfl⟩⟩,hj.eq_of_nhds.symm⟩
  · exact Or.inl hz.eq_of_nhds

omit [T2Space K] in
theorem ckGlueMap_relativelyCompact [CompleteSpace Y] (M : ℕ → ℝ)
    (hloc : LocallyFinite (fun j => tsupport (θ j)))
    (hdis : ∀ i j, i ≠ j → Disjoint (tsupport (θ i)) (tsupport (θ j)))
    (hunit : ∀ j x, 0 ≤ θ j x ∧ θ j x ≤ 1)
    (hH : ∀ j, IsCompact (closure (Set.range (H j))))
    (hbound : ∀ j z, ‖H j z‖ ≤ M j) (hlim : Tendsto M atTop (𝓝 0)) :
    IsCompact (closure (Set.range (ckGlueMap t n s b θ H))) := by
  apply isCompact_of_totallyBounded_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  exact (small_union_totallyBounded (fun j => scaledCompactImage (H j)) M
    (fun j => (scaledCompactImage_compact (H j) (hH j)).totallyBounded)
    (fun j _ h => scaledCompactImage_norm_le (H j) (M j) (hbound j) h) hlim).subset
      (ckGlueMap_range_subset t n s b θ H hloc hdis hunit)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.small_union_totallyBounded
#print axioms FarmerJohnson.CK.scaledCompactImage_compact
#print axioms FarmerJohnson.CK.scaledCompactImage_norm_le
#print axioms FarmerJohnson.CK.ckGlueMap_range_subset
#print axioms FarmerJohnson.CK.ckGlueMap_relativelyCompact

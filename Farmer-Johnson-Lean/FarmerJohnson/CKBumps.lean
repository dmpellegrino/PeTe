import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Lattice

/-! Finite disjoint bumps on a compact Hausdorff space. We first
separate each point from the other finitely many points by Urysohn.
A continuous positive-part construction imposes a fixed margin,
so the resulting topological supports really are disjoint. -/
open scoped BigOperators
namespace FarmerJohnson.CK
noncomputable section
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {ι : Type*} [Fintype ι]

/-- For each label, a function taking one at that point and zero at
all the other selected points, with values in the unit interval. -/
theorem exists_raw_bumps (s : ι ↪ K) :
    ∃ f : ι → C(K,ℝ), (∀ i t, 0 ≤ f i t ∧ f i t ≤ 1) ∧
      (∀ i, f i (s i) = 1) ∧ ∀ i j, i ≠ j → f i (s j) = 0 := by
  classical
  have H (i : ι) : ∃ f : C(K,ℝ), (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧ f (s i) = 1 ∧
      ∀ j, i ≠ j → f (s j) = 0 := by
    let A : Set K := s '' ({i}ᶜ : Set ι)
    have hA : A.Finite := (Set.toFinite ({i}ᶜ : Set ι)).image s
    have hD : Disjoint A ({s i} : Set K) := by
      rw [Set.disjoint_left]
      intro t ht hti
      obtain ⟨j,hj,rfl⟩ := ht
      exact hj (Set.mem_singleton_iff.mpr (s.injective (Set.mem_singleton_iff.mp hti)))
    obtain ⟨f,h0,h1,hunit⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed isClosed_singleton hD
    refine ⟨f,hunit,h1 (Set.mem_singleton _),?_⟩
    intro j hj
    exact h0 ⟨j, by simpa [Set.mem_singleton_iff,ne_comm] using hj, rfl⟩
  choose f hf hf1 hf0 using H
  exact ⟨f,hf,hf1,hf0⟩

def marginBump (f : ι → C(K,ℝ)) (i : ι) : C(K,ℝ) :=
  ((4:ℝ) • f i - (2:ℝ) • (∑ j, f j) - 1) ⊔ 0

omit [CompactSpace K] [T2Space K] in
theorem marginBump_apply (f : ι → C(K,ℝ)) (i : ι) (t : K) :
    marginBump f i t = max (4*f i t - 2*∑ j, f j t - 1) 0 := by
  simp [marginBump,ContinuousMap.sup_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    smul_eq_mul]

omit [CompactSpace K] [T2Space K] in
theorem marginBump_unit (f : ι → C(K,ℝ)) (hf : ∀ i t, 0 ≤ f i t ∧ f i t ≤ 1)
    (i : ι) (t : K) : 0 ≤ marginBump f i t ∧ marginBump f i t ≤ 1 := by
  rw [marginBump_apply]
  refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
  have h := Finset.single_le_sum (f := fun j => f j t) (fun j _ => (hf j t).1)
    (Finset.mem_univ i)
  linarith [(hf i t).2]

omit [CompactSpace K] [T2Space K] in
theorem marginBump_eq_one (s : ι → K) (f : ι → C(K,ℝ))
    (h1 : ∀ i, f i (s i) = 1) (h0 : ∀ i j, i ≠ j → f i (s j) = 0) (i : ι) :
    marginBump f i (s i) = 1 := by
  classical
  have hsum : ∑ j, f j (s i) = 1 := by
    rw [Finset.sum_eq_single i]
    · exact h1 i
    · intro j _ hj
      exact h0 j i hj
    · simp
  rw [marginBump_apply,h1,hsum]
  norm_num

omit [CompactSpace K] [T2Space K] in
theorem marginBump_disjoint (f : ι → C(K,ℝ)) (hf : ∀ i t, 0 ≤ f i t ∧ f i t ≤ 1)
    {i j : ι} (hij : i ≠ j) (t : K) :
    marginBump f i t = 0 ∨ marginBump f j t = 0 := by
  classical
  by_contra! H
  have h1 : 0 < marginBump f i t := lt_of_le_of_ne (marginBump_unit f hf i t).1 (Ne.symm H.1)
  have h2 : 0 < marginBump f j t := lt_of_le_of_ne (marginBump_unit f hf j t).1 (Ne.symm H.2)
  rw [marginBump_apply,lt_max_iff] at h1 h2
  have H1 := h1.resolve_right (lt_irrefl _)
  have H2 := h2.resolve_right (lt_irrefl _)
  have hsum : f i t + f j t ≤ ∑ l, f l t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_add_left (Finset.single_le_sum (fun l _ => (hf l t).1)
      (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)) _
  linarith

omit [CompactSpace K] [T2Space K] in
theorem marginBump_tsupport_closed_region (f : ι → C(K,ℝ)) (i : ι) :
    tsupport (marginBump f i : K → ℝ) ⊆ {t | 1 ≤ 4*f i t - 2*∑ j, f j t} := by
  let g : C(K,ℝ) := (4:ℝ) • f i - (2:ℝ) • (∑ j, f j)
  change closure (Function.support (marginBump f i : K → ℝ)) ⊆ _
  apply closure_minimal
  · intro t ht
    have ht' := Function.mem_support.mp ht
    rw [marginBump_apply] at ht'
    change 1 ≤ 4 * f i t - 2 * ∑ j, f j t
    by_contra! h
    exact ht' (max_eq_right (by linarith))
  · have hclosed : IsClosed (g ⁻¹' Set.Ici (1:ℝ)) := isClosed_Ici.preimage g.continuous
    convert hclosed using 1
    ext t
    simp [g,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

omit [CompactSpace K] [T2Space K] in
theorem marginBump_tsupport_disjoint (f : ι → C(K,ℝ))
    (hf : ∀ i t, 0 ≤ f i t ∧ f i t ≤ 1) {i j : ι} (hij : i ≠ j) :
    Disjoint (tsupport (marginBump f i : K → ℝ)) (tsupport (marginBump f j : K → ℝ)) := by
  classical
  rw [Set.disjoint_left]
  intro t hi hj
  have hi' := marginBump_tsupport_closed_region f i hi
  have hj' := marginBump_tsupport_closed_region f j hj
  change 1 ≤ 4*f i t - 2*∑ l, f l t at hi'
  change 1 ≤ 4*f j t - 2*∑ l, f l t at hj'
  have hsum : f i t + f j t ≤ ∑ l, f l t := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact add_le_add_left (Finset.single_le_sum (fun l _ => (hf l t).1)
      (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)) _
  linarith

/-- The margin construction supplies the support-disjoint Urysohn
bumps needed for the isometric section. -/
theorem exists_disjoint_bumps (s : ι ↪ K) :
    ∃ ψ : ι → C(K,ℝ), (∀ i t, 0 ≤ ψ i t ∧ ψ i t ≤ 1) ∧
      (∀ i, ψ i (s i) = 1) ∧
      (∀ i j, i ≠ j → ∀ t, ψ i t = 0 ∨ ψ j t = 0) ∧
      ∀ i j, i ≠ j → Disjoint (tsupport (ψ i : K → ℝ)) (tsupport (ψ j : K → ℝ)) := by
  obtain ⟨f,hf,h1,h0⟩ := exists_raw_bumps s
  exact ⟨marginBump f,marginBump_unit f hf,marginBump_eq_one s f h1 h0,
    fun _ _ hij t => marginBump_disjoint f hf hij t,
    fun _ _ hij => marginBump_tsupport_disjoint f hf hij⟩

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.exists_raw_bumps
#print axioms FarmerJohnson.CK.marginBump_apply
#print axioms FarmerJohnson.CK.marginBump_unit
#print axioms FarmerJohnson.CK.marginBump_eq_one
#print axioms FarmerJohnson.CK.marginBump_disjoint
#print axioms FarmerJohnson.CK.marginBump_tsupport_closed_region
#print axioms FarmerJohnson.CK.marginBump_tsupport_disjoint
#print axioms FarmerJohnson.CK.exists_disjoint_bumps

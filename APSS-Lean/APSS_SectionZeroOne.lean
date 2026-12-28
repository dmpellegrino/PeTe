import APSS_SectionEquality
import APSS_GaussianBandSum
import Mathlib.Data.Nat.Pairing
open Set MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped BigOperators ENNReal Topology
namespace APSS
set_option maxHeartbeats 1000000

theorem finiteSquare_section_bound (A : ℕ → ℕ → ℝ) (N : ℕ) {p q : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q)
    (hs : ∀ i j, N ≤ i ∨ N ≤ j → A i j = 0) :
    ∀ k : ℕ, matrixOperator p q (fun (i j : Fin k) => A i j) ≤
      ∑ i : Fin N, ∑ j : Fin N, |A i j| := by
  intro k
  have hq0 : 0 < q := by linarith
  by_cases hk : k ≤ N
  · exact (sectionOperator_monotone A hp hq0 hk).trans (matrixOperator_le_entrySum hp hq _)
  · have hNk : N ≤ k := le_of_lt (Nat.lt_of_not_ge hk)
    refine (matrixOperator_le_entrySum hp hq _).trans ?_
    have he (i : ℕ) : (∑ j ∈ Finset.range k, |A i j|) = ∑ j ∈ Finset.range N, |A i j| := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hNk)
      intro j _ hj
      rw [hs i j (Or.inr (Nat.le_of_not_gt (fun hn => hj (Finset.mem_range.mpr hn)))),abs_zero]
    have hs' (i : ℕ) (hi : N ≤ i) : (∑ j ∈ Finset.range N, |A i j|) = 0 := by
      simp_rw [hs i _ (Or.inl hi),abs_zero,Finset.sum_const_zero]
    have heen (l : ℕ) : (∑ i : Fin l, ∑ j : Fin l, |A i j|) =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |A i j| := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range l, |A i j|)]
      apply Finset.sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (fun j => |A i j|) l
    rw [heen,heen]
    simp_rw [he]
    apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr hNk)
    intro i _ hi
    exact hs' i (Nat.le_of_not_gt (fun hn => hi (Finset.mem_range.mpr hn)))

theorem finiteSquare_perturbation (M A : ℕ → ℕ → ℝ) (N : ℕ) {p q v : ℝ}
    (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hs : ∀ i j, N ≤ i ∨ N ≤ j → A i j = 0) :
    infiniteSectionNorm (fun i j => M i j + A i j) p q < ⊤ ↔
      infiniteSectionNorm M p q < ⊤ := by
  have hq := hqv.left_pos
  have hq1 : 1 ≤ q := hqv.lt.le
  let B := ∑ i : Fin N, ∑ j : Fin N, |A i j|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [infiniteSectionNorm_finite_iff _ hp hq, infiniteSectionNorm_finite_iff _ hp hq]
  constructor
  · rintro ⟨S,hS,h⟩
    refine ⟨S+B,add_nonneg hS hB,(sectionOperator_bound_iff M hp hq (add_nonneg hS hB)).mp ?_⟩
    intro k
    have hsum := (sectionOperator_bound_iff (fun i j => M i j + A i j) hp hq hS).mpr h k
    have hneg := finiteSquare_section_bound (fun i j => -A i j) N hp hq1 (fun i j hij => by rw [hs i j hij,neg_zero]) k
    simp only [abs_neg] at hneg
    have H := matrixOperator_add_le (fun (i j : Fin k) => M i j+A i j) (fun (i j : Fin k) => -A i j) hp hqv
    have he : (fun (i j : Fin k) => M i j + A i j) + (fun (i j : Fin k) => -A i j) =
          (fun (i j : Fin k) => M i j) := by ext i j; simp
    rw [he] at H
    exact H.trans (add_le_add hsum hneg)
  · rintro ⟨S,hS,h⟩
    refine ⟨S+B,add_nonneg hS hB,(sectionOperator_bound_iff (fun i j => M i j+A i j) hp hq (add_nonneg hS hB)).mp ?_⟩
    intro k
    have H := matrixOperator_add_le (fun (i j : Fin k) => M i j) (fun (i j : Fin k) => A i j) hp hqv
    exact H.trans (add_le_add ((sectionOperator_bound_iff M hp hq hS).mpr h k)
      (finiteSquare_section_bound A N hp hq1 hs k))

/-- Tail events of independent sub-sigma-algebras have measure zero or one,
    obtained from independence of disjoint groups and increasing unions. -/
theorem independent_tail_zero_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : ℕ → MeasurableSpace Ω)
    (hle : ∀ n, s n ≤ mΩ) (hind : iIndep s μ)
    (E : Set Ω) (hE : ∀ k : ℕ, MeasurableSet[⨆ n ≥ k, s n] E) :
    μ E = 0 ∨ μ E = 1 := by
  let tail := ⨅ k : ℕ, ⨆ n ≥ k, s n
  let head := fun k : ℕ => ⨆ n < k, s n
  have htm : tail ≤ mΩ := (iInf_le _ 0).trans (iSup₂_le fun n _ => hle n)
  have hhm : ∀ k, head k ≤ mΩ := fun _ => iSup₂_le fun n _ => hle n
  have hhead : Monotone head := by
    intro k l hkl
    change (⨆ n : ℕ, ⨆ (_ : n < k), s n) ≤ ⨆ n : ℕ, ⨆ (_ : n < l), s n
    exact iSup₂_le fun n hn => le_iSup_of_le n (le_iSup_of_le (lt_of_lt_of_le hn hkl) le_rfl)
  have hI (k : ℕ) : Indep (head k) tail μ := by
    have hd : Disjoint (Set.Iio k) (Set.Ici k) := Set.disjoint_left.mpr (fun n hn hk => (not_le_of_gt (show n < k from hn)) (show k ≤ n from hk))
    have H := indep_iSup_of_disjoint hle hind hd
    exact indep_of_indep_of_le_right H (iInf_le _ k)
  have H := indep_iSup_of_monotone hI hhm htm hhead
  have hle' : tail ≤ ⨆ k, head k := by
    refine (iInf_le _ 0).trans (iSup₂_le fun n _ => ?_)
    have hn : s n ≤ head (n+1) := by
      change s n ≤ ⨆ j : ℕ, ⨆ (_ : j < n+1), s j
      exact le_iSup_of_le n (le_iSup_of_le (Nat.lt_succ_self n) le_rfl)
    exact hn.trans (le_iSup head (n+1))
  have Hself : Indep tail tail μ := indep_of_indep_of_le_left H hle'
  have hEt : MeasurableSet[tail] E := measurableSet_iInf.mpr hE
  have hprod := (Hself.indepSet_of_measurableSet hEt hEt).measure_inter_eq_mul
  rw [Set.inter_self] at hprod
  by_cases h0 : μ E = 0
  · exact Or.inl h0
  · right
    have H' : 1 * μ E = μ E * μ E := by simpa using hprod
    exact ((ENNReal.mul_left_inj h0 (measure_ne_top μ E)).mp H').symm

theorem matrix_norm_zero_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    {p q v : ℝ} (hp : 0 < p) (hqv : q.HolderConjugate v)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => M ij.1 ij.2) μ) :
    μ {ω | infiniteSectionNorm (fun i j => M i j ω) p q = ⊤} = 0 ∨
      μ {ω | infiniteSectionNorm (fun i j => M i j ω) p q = ⊤} = 1 := by
  let s : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (M n.unpair.1 n.unpair.2) (inferInstance : MeasurableSpace ℝ)
  have hs : ∀ n, s n ≤ mΩ := fun n => (hm _ _).comap_le
  have hI : iIndep s μ := (hind.precomp Nat.pairEquiv.symm.injective).iIndep
  apply independent_tail_zero_one μ s hs hI
  intro k
  let T : ℕ → ℕ → Ω → ℝ := fun i j ω => if k ≤ Nat.pair i j then M i j ω else 0
  let head : ℕ → ℕ → Ω → ℝ := fun i j ω => if k ≤ Nat.pair i j then 0 else M i j ω
  have he : ∀ ω, (fun i j => T i j ω + head i j ω) = fun i j => M i j ω := by
    intro ω
    funext i j
    by_cases h : k ≤ Nat.pair i j <;> simp [T,head,h]
  have hhead : ∀ ω i j, k ≤ i ∨ k ≤ j → head i j ω = 0 := by
    intro ω i j h
    have h' : k ≤ Nat.pair i j := h.elim (fun hi => hi.trans (Nat.left_le_pair i j))
      (fun hj => hj.trans (Nat.right_le_pair i j))
    simp [head,h']
  have hb : ∀ ω, infiniteSectionNorm (fun i j => M i j ω) p q = ⊤ ↔
        infiniteSectionNorm (fun i j => T i j ω) p q = ⊤ := by
    intro ω
    have H := finiteSquare_perturbation (fun i j => T i j ω) (fun i j => head i j ω) k hp hqv (hhead ω)
    rw [he ω] at H
    simpa only [not_lt, top_le_iff] using not_congr H
  have hmeas : ∀ i j, Measurable[⨆ n ≥ k, s n] (T i j) := by
    intro i j
    by_cases h : k ≤ Nat.pair i j
    · have hle : s (Nat.pair i j) ≤ ⨆ n ≥ k, s n := le_iSup_of_le (Nat.pair i j) (le_iSup_of_le h le_rfl)
      have hm' : Measurable[s (Nat.pair i j)] (M i j) := by
        apply Measurable.of_comap_le
        simp [s,Nat.unpair_pair]
      have hm'' : Measurable[⨆ n ≥ k, s n] (M i j) := hm'.mono hle le_rfl
      simpa [T,h] using hm''
    · simp [T,h,measurable_const]
  have hmeas' := @infiniteSectionNorm_measurable Ω (⨆ n ≥ k, s n) T p q hp hqv.left_pos hmeas
  have hset : MeasurableSet[⨆ n ≥ k, s n] {ω | infiniteSectionNorm (fun i j => T i j ω) p q = ⊤} :=
    measurableSet_eq_fun hmeas' measurable_const
  have hEq : {ω | infiniteSectionNorm (fun i j => M i j ω) p q = ⊤} =
      {ω | infiniteSectionNorm (fun i j => T i j ω) p q = ⊤} := Set.ext hb
  rwa [hEq]

#print axioms matrix_norm_zero_one
#print axioms independent_tail_zero_one
#print axioms finiteSquare_section_bound
#print axioms finiteSquare_perturbation
end APSS

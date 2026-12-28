import APSS_SectionQOneLip
import APSS_SectionZeroOne
open Set MeasureTheory ProbabilityTheory Filter MeasurableSpace
open scoped BigOperators ENNReal Topology
namespace APSS
set_option maxHeartbeats 1000000

theorem qone_finiteSquare_perturbation (M A : ℕ → ℕ → ℝ) (N : ℕ) {p : ℝ}
    (hp : 0 < p)
    (hs : ∀ i j, N ≤ i ∨ N ≤ j → A i j = 0) :
    infiniteSectionNorm (fun i j => M i j + A i j) p 1 < ⊤ ↔
      infiniteSectionNorm M p 1 < ⊤ := by
  have hq : (0:ℝ) < 1 := by norm_num
  have hq1 : (1:ℝ) ≤ 1 := le_rfl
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
    have H := qone_operator_add_le (fun (i j : Fin k) => M i j+A i j) (fun (i j : Fin k) => -A i j) hp
    have he : (fun (i j : Fin k) => M i j + A i j) + (fun (i j : Fin k) => -A i j) =
          (fun (i j : Fin k) => M i j) := by ext i j; simp
    rw [he] at H
    exact H.trans (add_le_add hsum hneg)
  · rintro ⟨S,hS,h⟩
    refine ⟨S+B,add_nonneg hS hB,(sectionOperator_bound_iff (fun i j => M i j+A i j) hp hq (add_nonneg hS hB)).mp ?_⟩
    intro k
    have H := qone_operator_add_le (fun (i j : Fin k) => M i j) (fun (i j : Fin k) => A i j) hp
    exact H.trans (add_le_add ((sectionOperator_bound_iff M hp hq hS).mpr h k)
      (finiteSquare_section_bound A N hp hq1 hs k))

theorem qone_matrix_norm_zero_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    {p : ℝ} (hp : 0 < p)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => M ij.1 ij.2) μ) :
    μ {ω | infiniteSectionNorm (fun i j => M i j ω) p 1 = ⊤} = 0 ∨
      μ {ω | infiniteSectionNorm (fun i j => M i j ω) p 1 = ⊤} = 1 := by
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
  have hb : ∀ ω, infiniteSectionNorm (fun i j => M i j ω) p 1 = ⊤ ↔
        infiniteSectionNorm (fun i j => T i j ω) p 1 = ⊤ := by
    intro ω
    have H := qone_finiteSquare_perturbation (fun i j => T i j ω) (fun i j => head i j ω) k hp (hhead ω)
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
  have hmeas' := @infiniteSectionNorm_measurable Ω (⨆ n ≥ k, s n) T p 1 hp (by norm_num) hmeas
  have hset : MeasurableSet[⨆ n ≥ k, s n] {ω | infiniteSectionNorm (fun i j => T i j ω) p 1 = ⊤} :=
    measurableSet_eq_fun hmeas' measurable_const
  have hEq : {ω | infiniteSectionNorm (fun i j => M i j ω) p 1 = ⊤} =
      {ω | infiniteSectionNorm (fun i j => T i j ω) p 1 = ⊤} := Set.ext hb
  rwa [hEq]

#print axioms qone_finiteSquare_perturbation
#print axioms qone_matrix_norm_zero_one
end APSS

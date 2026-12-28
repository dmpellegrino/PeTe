import APSS_SectionZeroOne
open Set Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Extended section norm for any family of finite matrix norms. -/
def generalSectionNorm (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ) (M : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (N n (fun i j => M i j))

theorem generalSectionNorm_finite_iff
    (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ) (M : ℕ → ℕ → ℝ) :
    generalSectionNorm N M < ⊤ ↔ ∃ S : ℝ, 0 ≤ S ∧ ∀ n, N n (fun i j => M i j) ≤ S := by
  constructor
  · intro h
    refine ⟨(generalSectionNorm N M).toReal,ENNReal.toReal_nonneg,?_⟩
    intro n
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal h.ne]
    exact le_iSup (fun n => ENNReal.ofReal (N n (fun i j => M i j))) n
  · rintro ⟨S,hS,h⟩
    exact (iSup_le fun n => ENNReal.ofReal_le_ofReal (h n)).trans_lt ENNReal.ofReal_lt_top

theorem generalSectionNorm_measurable {Ω : Type*} [MeasurableSpace Ω]
    (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ) (hN : ∀ n, Measurable (N n))
    (M : ℕ → ℕ → Ω → ℝ) (hm : ∀ i j, Measurable (M i j)) :
    Measurable (fun ω => generalSectionNorm N (fun i j => M i j ω)) := by
  apply Measurable.iSup
  intro n
  apply Measurable.ennreal_ofReal
  apply (hN n).comp
  exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hm i j

/-- A finite-support perturbation does not change finiteness of a section norm,
provided the finite norms satisfy the triangle inequality and entry-sum bound. -/
theorem generalSectionNorm_perturbation
    (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ)
    (hadd : ∀ n (A B : Fin n → Fin n → ℝ), N n (A+B) ≤ N n A + N n B)
    (hentry : ∀ n (A : Fin n → Fin n → ℝ), N n A ≤ ∑ i, ∑ j, |A i j|)
    (M A : ℕ → ℕ → ℝ) (k : ℕ)
    (hs : ∀ i j, k ≤ i ∨ k ≤ j → A i j = 0) :
    generalSectionNorm N (fun i j => M i j+A i j) < ⊤ ↔ generalSectionNorm N M < ⊤ := by
  let B := ∑ i : Fin k, ∑ j : Fin k, |A i j|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum (l : ℕ) : (∑ i : Fin l, ∑ j : Fin l, |A i j|) ≤ B := by
    let L := max l k
    have hle : (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |A i j|) ≤
        ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, |A i j| := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left l k)) (fun _ _ _ => by positivity)).trans ?_
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (le_max_left l k)) (fun _ _ _ => abs_nonneg _)
    have he (i : ℕ) : (∑ j ∈ Finset.range L, |A i j|) = ∑ j ∈ Finset.range k, |A i j| := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right l k))
      intro j _ hj
      rw [hs i j (Or.inr (Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h)))),abs_zero]
    have hs' (i : ℕ) (hi : k ≤ i) : (∑ j ∈ Finset.range k, |A i j|) = 0 := by
      simp_rw [hs i _ (Or.inl hi),abs_zero,Finset.sum_const_zero]
    have hEq (n : ℕ) : (∑ i : Fin n, ∑ j : Fin n, |A i j|) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |A i j| := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range n, |A i j|)]
      apply Finset.sum_congr rfl
      intro i _
      exact Fin.sum_univ_eq_sum_range (fun j => |A i j|) n
    change _ ≤ ∑ i : Fin k, ∑ j : Fin k, |A i j|
    rw [hEq,hEq]
    refine hle.trans (le_of_eq ?_)
    simp_rw [he]
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right l k))
    intro i _ hi
    exact hs' i (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h)))
  rw [generalSectionNorm_finite_iff,generalSectionNorm_finite_iff]
  constructor
  · rintro ⟨S,hS,h⟩
    refine ⟨S+B,add_nonneg hS hB,fun l => ?_⟩
    have H := hadd l (fun i j => M i j+A i j) (fun i j => -A i j)
    have E : (fun (i j : Fin l) => M i j+A i j) + (fun (i j : Fin l) => -A i j) = (fun (i j : Fin l) => M i j) := by
      ext i j; simp
    rw [E] at H
    refine H.trans (add_le_add (h l) ?_)
    exact (hentry l _).trans (by simpa only [abs_neg] using hsum l)
  · rintro ⟨S,hS,h⟩
    exact ⟨S+B,add_nonneg hS hB,fun l =>
      (hadd l (fun i j => M i j) (fun i j => A i j)).trans
        (add_le_add (h l) ((hentry l _).trans (hsum l)))⟩

theorem generalSectionNorm_zero_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ → ℕ → Ω → ℝ)
    (N : ∀ n : ℕ, (Fin n → Fin n → ℝ) → ℝ)
    (hN : ∀ n, Measurable (N n))
    (hadd : ∀ n (A B : Fin n → Fin n → ℝ), N n (A+B) ≤ N n A + N n B)
    (hentry : ∀ n (A : Fin n → Fin n → ℝ), N n A ≤ ∑ i, ∑ j, |A i j|)
    (hm : ∀ i j, Measurable (M i j))
    (hind : iIndepFun (fun ij : ℕ × ℕ => M ij.1 ij.2) μ) :
    μ {ω | generalSectionNorm N (fun i j => M i j ω) = ⊤} = 0 ∨
      μ {ω | generalSectionNorm N (fun i j => M i j ω) = ⊤} = 1 := by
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
  have hb : ∀ ω, generalSectionNorm N (fun i j => M i j ω) = ⊤ ↔
        generalSectionNorm N (fun i j => T i j ω) = ⊤ := by
    intro ω
    have H := generalSectionNorm_perturbation N hadd hentry (fun i j => T i j ω) (fun i j => head i j ω) k (hhead ω)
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
  have hmeas' := @generalSectionNorm_measurable Ω (⨆ n ≥ k, s n) N hN T hmeas
  have hset : MeasurableSet[⨆ n ≥ k, s n] {ω | generalSectionNorm N (fun i j => T i j ω) = ⊤} :=
    measurableSet_eq_fun hmeas' measurable_const
  have hEq : {ω | generalSectionNorm N (fun i j => M i j ω) = ⊤} =
      {ω | generalSectionNorm N (fun i j => T i j ω) = ⊤} := Set.ext hb
  rwa [hEq]


#print axioms generalSectionNorm_finite_iff
#print axioms generalSectionNorm_measurable
#print axioms generalSectionNorm_perturbation
#print axioms generalSectionNorm_zero_one
end
end APSS

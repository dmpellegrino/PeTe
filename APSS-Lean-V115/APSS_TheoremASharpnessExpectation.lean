import APSS_TheoremASharpnessArithmetic
import APSS_TheoremASparseLaw
import APSS_TheoremASharpnessMatrices
import APSS_TheoremASharpnessOperator

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

theorem sharp_integrable_finite {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ x, ‖f x‖)
  exact Filter.Eventually.of_forall fun x => Finset.single_le_sum
    (fun y _ => norm_nonneg (f y)) (Finset.mem_univ x)

theorem sharp_integral_event_lower {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (E : Set α) (c : ℝ) (hf : ∀ x, 0 ≤ f x) (hE : ∀ x ∈ E, c ≤ f x) :
    μ.real E*c ≤ ∫ x, f x ∂μ := by
  rw [← smul_eq_mul, ← integral_indicator_const c (MeasurableSet.of_discrete : MeasurableSet E)]
  apply integral_mono (sharp_integrable_finite μ _) (sharp_integrable_finite μ _)
  intro x
  by_cases h : x ∈ E
  · rw [Set.indicator_of_mem h]; exact hE x h
  · rw [Set.indicator_of_notMem h]; exact hf x

theorem sharp_sparse_exactly_one_real {I : Type*} [Fintype I] [DecidableEq I]
    {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (S : Finset I) :
    (sharpSparseProduct I ρ h₀ h₁).real (⋃ j ∈ S, sharpSparseOneEvent S j) =
      (S.card:ℝ)*ρ*(1-ρ)^(S.card-1) := by
  rw [Measure.real, sharpSparseExactlyOne_measure, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal h₀, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁)]

theorem sharp_sparse_hit_abs {a : ℝ} {x : Fin 3} (h : x ∈ sharpSparseHit) :
    |sharpSparseValue a x| = |a| := by
  fin_cases x <;> simp_all [sharpSparseHit,sharpSparseValue]

theorem sharp_sparse_miss_zero {a : ℝ} {x : Fin 3} (h : x ∈ sharpSparseMiss) :
    sharpSparseValue a x = 0 := by
  fin_cases x <;> simp_all [sharpSparseMiss,sharpSparseValue]

theorem sharp_sparse_diagonal_lower {n : ℕ} {p q a ρ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    ((n:ℝ)*ρ*(1-ρ)^(n-1))*|a| ≤
      ∫ ω, matrixOperator p q (fun i j => sharpDiagonal n i j * sharpSparseValue a (ω (i,j)))
        ∂(sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.map ⟨fun i => (i,i), fun i j h => congrArg Prod.fst h⟩
  let E : Set ((Fin n × Fin n) → Fin 3) := ⋃ j ∈ S, sharpSparseOneEvent S j
  let μ := sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁
  let f : ((Fin n × Fin n) → Fin 3) → ℝ := fun ω =>
    matrixOperator p q (fun i j => sharpDiagonal n i j * sharpSparseValue a (ω (i,j)))
  have hS : S.card = n := by simp [S]
  have H := sharp_integral_event_lower μ f E |a|
    (fun ω => Real.rpow_nonneg (matrixPowerSup_nonneg hp hq _) _) ?_
  · rw [show μ.real E = (n:ℝ)*ρ*(1-ρ)^(n-1) by
      dsimp [μ,E]; rw [sharp_sparse_exactly_one_real,hS]] at H
    exact H
  · intro ω hω
    simp only [E, Set.mem_iUnion] at hω
    obtain ⟨j,hj,hω⟩ := hω
    have Hhit : ω j ∈ sharpSparseHit := by
      have H := hω j hj
      simpa using H
    have Hdiag : j.1=j.2 := by
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
      rfl
    have Hentry := sharp_operator_entry hp hq
      (fun i j => sharpDiagonal n i j * sharpSparseValue a (ω (i,j))) j.1 j.2
    change _ ≤ f ω at Hentry
    rw [sharpDiagonal, if_pos Hdiag,one_mul,show (j.1,j.2)=j from Prod.eta _,sharp_sparse_hit_abs Hhit] at Hentry
    exact Hentry

theorem sharp_sparse_dense_lower {n : ℕ} {p q a ρ : ℝ}
    (hp : 0 < p) (hq : 1 ≤ q) (hn : 0 < n) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (n:ℝ)*((n:ℝ)*ρ*(1-ρ)^(n-1))*(|a| *(n:ℝ)^(-1/p)) ≤
      (n:ℝ)^(1-1/q) *
      (∫ ω, matrixOperator p q (fun i j => sharpSparseValue a (ω (i,j)))
        ∂(sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁)) := by
  classical
  let S (i : Fin n) : Finset (Fin n × Fin n) := Finset.univ.map
    ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  let E (i : Fin n) : Set ((Fin n × Fin n) → Fin 3) := ⋃ j ∈ S i, sharpSparseOneEvent (S i) j
  let μ := sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁
  let f : ((Fin n × Fin n) → Fin 3) → ℝ := fun ω =>
    matrixOperator p q (fun i j => sharpSparseValue a (ω (i,j)))
  have hS (i : Fin n) : (S i).card = n := by simp [S]
  let c := |a| *(n:ℝ)^(-1/p)
  let g (i : Fin n) := (E i).indicator (fun _ : (Fin n × Fin n) → Fin 3 => c)
  have hpoint (ω : (Fin n × Fin n) → Fin 3) :
      ∑ i, g i ω ≤ (n:ℝ)^(1-1/q)*f ω := by
    let T : Finset (Fin n) := Finset.univ.filter fun i => ω ∈ E i
    have hT : ∑ i, g i ω = (T.card:ℝ)*c := by
      simp only [g, Set.indicator_apply]
      rw [← Finset.sum_filter]
      simp [T,nsmul_eq_mul]
    rw [hT]
    apply sharp_operator_rows hp hq hn (abs_nonneg a)
    intro i hi
    have hω : ω ∈ E i := (Finset.mem_filter.mp hi).2
    simp only [E, Set.mem_iUnion] at hω
    obtain ⟨ij,hij,hω⟩ := hω
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hij
    have hj : (i,j) ∈ S i := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have Hhit : ω (i,j) ∈ sharpSparseHit := by simpa using hω (i,j) hj
    have hsingle : (∑ k, sharpSparseValue a (ω (i,k))) = sharpSparseValue a (ω (i,j)) := by
      rw [Finset.sum_eq_single j]
      · intro k _ hk
        have Hmem : (i,k) ∈ S i := Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
        have Hmiss := hω (i,k) Hmem
        have Hne : (i,k) ≠ (i,j) := fun h => hk (congrArg Prod.snd h)
        change ω (i,k) ∈ (if (i,k) = (i,j) then sharpSparseHit else sharpSparseMiss) at Hmiss
        simp only [if_neg Hne] at Hmiss
        exact sharp_sparse_miss_zero Hmiss
      · simp
    rw [hsingle,sharp_sparse_hit_abs Hhit]
  have H := integral_mono (sharp_integrable_finite μ (fun ω => ∑ i, g i ω))
    (sharp_integrable_finite μ (fun ω => (n:ℝ)^(1-1/q)*f ω)) hpoint
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => sharp_integrable_finite μ (g i))] at H
  have Hg (i : Fin n) : (∫ ω, g i ω ∂μ) = ((n:ℝ)*ρ*(1-ρ)^(n-1))*c := by
    change (∫ ω, (E i).indicator (fun _ => c) ω ∂μ) = _
    rw [integral_indicator_const c MeasurableSet.of_discrete,smul_eq_mul]
    dsimp [μ,E]
    rw [sharp_sparse_exactly_one_real,hS]
  simp_rw [Hg] at H
  simpa [c,nsmul_eq_mul,mul_assoc] using H

#print axioms sharp_sparse_dense_lower
#print axioms sharp_integrable_finite
#print axioms sharp_integral_event_lower
#print axioms sharp_sparse_exactly_one_real
#print axioms sharp_sparse_diagonal_lower
end
end APSS

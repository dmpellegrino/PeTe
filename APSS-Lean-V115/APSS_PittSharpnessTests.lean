import APSS_PittSharpnessSign
import APSS_TheoremASharpnessExpectation
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section
theorem pitt_sparse_signed_lower {n : ℕ} {p q a ρ : ℝ}
    (A : Fin n → Fin n → ℝ) (hA : ∀ i j, |A i j|=1)
    (hp : 0 < p) (hq : 1 ≤ q) (hn : 0 < n) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (n:ℝ)*((n:ℝ)*ρ*(1-ρ)^(n-1))*(|a| *(n:ℝ)^(-1/p)) ≤
      (n:ℝ)^(1-1/q) *
      (∫ ω, matrixOperator p q (fun i j => A i j*sharpSparseValue a (ω (i,j)))
        ∂(sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁)) := by
  classical
  let S (i : Fin n) : Finset (Fin n × Fin n) := Finset.univ.map
    ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  let E (i : Fin n) : Set ((Fin n × Fin n) → Fin 3) := ⋃ j ∈ S i, sharpSparseOneEvent (S i) j
  let μ := sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁
  let f : ((Fin n × Fin n) → Fin 3) → ℝ := fun ω =>
    matrixOperator p q (fun i j => A i j*sharpSparseValue a (ω (i,j)))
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
    have hsingle : (∑ k, A i k*sharpSparseValue a (ω (i,k))) = A i j*sharpSparseValue a (ω (i,j)) := by
      rw [Finset.sum_eq_single j]
      · intro k _ hk
        have Hmem : (i,k) ∈ S i := Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
        have Hmiss := hω (i,k) Hmem
        have Hne : (i,k) ≠ (i,j) := fun h => hk (congrArg Prod.snd h)
        change ω (i,k) ∈ (if (i,k) = (i,j) then sharpSparseHit else sharpSparseMiss) at Hmiss
        simp only [if_neg Hne] at Hmiss
        rw [sharp_sparse_miss_zero Hmiss,mul_zero]
      · simp
    rw [hsingle,abs_mul,hA,one_mul,sharp_sparse_hit_abs Hhit]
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

theorem pittDiagonal_operator_le {n : ℕ} {p q : ℝ} (hq : 0 < q) (hqp : q<p) :
    matrixOperator p q (sharpDiagonal n) ≤ (n:ℝ)^(1/q-1/p) := by
  have hp := hq.trans hqp
  unfold matrixOperator
  have HB : matrixPowerSup p q (sharpDiagonal n) ≤ ((n:ℝ)^(1/q-1/p))^q := by
    unfold matrixPowerSup
    apply csSup_le ⟨_,Set.mem_range_self (matrixTestZero n p hp)⟩
    rintro _ ⟨x,rfl⟩
    have hx (i : Fin n) : matrixRowPower q (sharpDiagonal n i) x.val = |x.val i|^q := by
      unfold matrixRowPower
      have E : ∑ j, sharpDiagonal n i j * x.val j = x.val i := by
        rw [Finset.sum_eq_single i]
        · simp [sharpDiagonal]
        · intro j _ hj; simp [sharpDiagonal,Ne.symm hj]
        · simp
      rw [E]
    simp_rw [hx]
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (∑ i,|x.val i|^q)^(1/q))
      (sharp_finite_power_ball hq hqp x) hq.le
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hq.ne',Real.rpow_one] at H
    exact H
  have H := Real.rpow_le_rpow (matrixPowerSup_nonneg hp hq _) HB (by positivity : 0 ≤ 1/q)
  rw [← Real.rpow_mul (by positivity),mul_one_div_cancel hq.ne',Real.rpow_one] at H
  exact H

#print axioms pitt_sparse_signed_lower
#print axioms pittDiagonal_operator_le
end
end APSS

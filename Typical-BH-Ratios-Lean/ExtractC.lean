import Full
import Moments
namespace TypicalBH
open Torus Moments MeasureTheory Finset
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
lemma onePhase (l : ℕ) (z : T 1) :
    (z 0:ℂ)^l = X (fun _ => (l:ℤ)) z := by
  simp [X]

set_option maxHeartbeats 650000 in
theorem finiteExtraction (m k : ℕ) (hk : m < k) (u : T n) (r : ℝ) :
    (∫ z : T 1, (∏ j, ∑ l ∈ range k, ((r:ℂ)*(u j:ℂ)*(z 0:ℂ))^l) *
      conj ((z 0:ℂ)^m) ∂μ 1) = (r:ℂ)^m * Q (full m n) u := by
  classical
  let S := Fintype.piFinset (fun _ : Fin n => range k)
  let b := fun i : Fin n → ℕ => ∑ j, i j
  let c := fun i : Fin n → ℕ => (r:ℂ)^(b i) * ∏ j, (u j:ℂ)^i j
  let e := fun i : Fin n → ℕ => (fun _ : Fin 1 => (b i:ℤ)) - (fun _ => (m:ℤ))
  have he (z : T 1) : (∏ j, ∑ l ∈ range k, ((r:ℂ)*(u j:ℂ)*(z 0:ℂ))^l) *
      conj ((z 0:ℂ)^m) = ∑ i ∈ S, c i * X (e i) z := by
    rw [prod_univ_sum (fun _ : Fin n => range k)
      (fun j l => ((r:ℂ)*(u j:ℂ)*(z 0:ℂ))^l), sum_mul]
    apply sum_congr rfl
    intro i _
    simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    unfold e
    rw [← diffX, ← onePhase, ← onePhase]
    unfold c b
    ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (show Continuous (fun z : T 1 => c i * X (e i) z) from continuous_const.mul (contX (e i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have hs : S.filter (fun i => b i = m) = full m n := by
    ext i
    rw [mem_filter, mem_full]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_range.mpr (lt_of_le_of_lt (single_le_sum (f := i)
      (fun _ _ => Nat.zero_le _) (mem_univ j)) (by rw [h]; exact hk))
  calc
    _ = ∑ i ∈ S, if b i = m then c i else 0 := by
      apply sum_congr rfl
      intro i _
      rw [integral_const_mul]
      split_ifs with h
      · simp [e, h, X, Measure.real]
      · have hz : e i ≠ 0 := fun h0 => h (by
          have t := congrFun h0 0
          simp [e] at t
          omega)
        rw [orth _ hz, mul_zero]
    _ = _ := by
      rw [← sum_filter, hs, ← sum_attach, Q, mul_sum]
      apply sum_congr rfl
      intro i _
      have h : b i.val = m := mem_full.mp i.property
      simp only [c,h]
#print axioms finiteExtraction
end
end TypicalBH

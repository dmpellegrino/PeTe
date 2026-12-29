import Qudit_B_Complex
import Qudit_B_Scale
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditOrtho
open QuditLemma61 QuditLocalHS QuditComplex QuditScale QuditDilation QuditLocal
noncomputable section
variable {K n m : ℕ}
set_option maxHeartbeats 900000

theorem trace_expand (X Y : Space K →L[ℂ] Space K) :
    normalizedTrace (X† ∘L Y) =
    (1 / (K:ℂ)) * ∑ i : Fin K, ∑ j : Fin K, star (X (e i) j) * Y (e i) j := by
  unfold normalizedTrace
  rw [Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [col_eq_e]
  change ((X†) (Y (e i))) i = _
  rw [← inner_e i ((X†) (Y (e i)))]
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, tsum_fintype]
  simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]

theorem real_entry (A B : Mat n) :
    ⟪pack A, pack B⟫_ℝ = ∑ j, ∑ i, (B i j * A i j) / (dim n : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  change (B i j / Real.sqrt (dim n)) * star (A i j / Real.sqrt (dim n)) = _
  rw [star_trivial,div_mul_div_comm,Real.mul_self_sqrt (by positivity)]

theorem scaled_trace (p : Pad n m K) (A B : Mat n) (r : ℝ)
    (h : r^2 / (K:ℝ) = 1 / (dim n : ℝ)) :
    normalizedTrace ((r • liftOp p A)† ∘L (r • liftOp p B)) = (⟪pack A,pack B⟫_ℝ : ℂ) := by
  rw [trace_expand,real_entry]
  rw [← Equiv.sum_comp p (fun i => ∑ j : Fin K,
      star ((r • liftOp p A) (e i) j) * (r • liftOp p B) (e i) j)]
  have hrow (i : Idx n ⊕ Fin m) :
      ∑ j : Fin K, star ((r • liftOp p A) (e (p i)) j) * (r • liftOp p B) (e (p i)) j =
      ∑ j : Idx n ⊕ Fin m, star ((r:ℂ) * padded A j i) * ((r:ℂ) * padded B j i) := by
    rw [← Equiv.sum_comp p (fun j => star ((r • liftOp p A) (e (p i)) j) *
      (r • liftOp p B) (e (p i)) j)]
    simp only [ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,entry]
  simp_rw [hrow]
  simp only [Fintype.sum_sum_type (α₁:=Idx n) (α₂:=Fin m),padded,mul_zero,star_zero,zero_mul,Finset.sum_const_zero,add_zero,
    star_mul',Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_mul,Finset.mul_sum]
  have hc : (r:ℂ)^2 / (K:ℂ) = 1 / (dim n : ℂ) := by
    simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_one] using congrArg Complex.ofReal h
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  linear_combination ((A i j:ℂ) * B i j) * hc

theorem local_family (hK : 2 ≤ K) :
    ∃ q : ℕ, (∃ r : ℕ, q = 2^r) ∧ q ≤ K ∧ K ≤ 12288*q ∧
      ∃ H : Fin q → (Space K →L[ℂ] Space K), (∀ i, (H i)† = H i) ∧
      (∀ i, normalizedTrace (H i) = 0) ∧
      (∀ i j, normalizedTrace ((H i)† ∘L H j) = if i=j then 1 else 0) ∧
      ∀ t : Fin q → ℝ, ‖∑ i, t i • H i‖ ≤ 128 * Real.sqrt (∑ i, t i^2) := by
  obtain ⟨n,m,q,hn,hm,hq,hqk,hkq,p,H,hO,hh,hb⟩ := all_dimensions hK
  have he := Fintype.card_congr p
  simp only [Idx,Fintype.card_sum,Fintype.card_fin] at he
  have hl : n+n ≤ K := by omega
  have hu : K ≤ 3*n := by omega
  have h := (correction hn hl hu).2.2
  have h' : factor K n ^ 2 / K = 1 / (dim n : ℝ) := by
    simpa only [dim,Idx,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] using h
  refine ⟨q,hq,hqk,hkq,fun i => factor K n • liftOp p (H i), ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [← Complex.coe_smul (factor K n),map_smulₛₗ,Complex.conj_ofReal,(hh i).1]
  · intro i
    dsimp only
    have h0 := (hh i).2
    unfold normalizedTrace at h0 ⊢
    simp only [ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul,
      ← Finset.mul_sum]
    rw [mul_left_comm,h0,mul_zero]
  · intro i j
    dsimp only
    rw [scaled_trace p _ _ _ h',orthonormal_iff_ite.mp hO i j]
    split <;> simp
  · exact scaled_bound hn hl hu (fun i => liftOp p (H i)) hb

#print axioms local_family
end
end QuditOrtho

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open scoped BigOperators Topology
open Filter
namespace QuditExponentArithmetic

theorem sum_fin_cast (d : ℕ) :
    (∑ j : Fin d, (j.val : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    change (∑ i : Fin d, (i.val : ℝ)) + (d : ℝ) = _
    push_cast
    rw [ih]
    ring

theorem exponent_sum (d : ℕ) (hd : 0 < d) :
    (∑ j : Fin d, (j.val : ℝ) / (2 * (d : ℝ))) = ((d : ℝ) - 1) / 4 := by
  rw [← Finset.sum_div, sum_fin_cast]
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp
  ring

theorem mixed_product (d : ℕ) (hd : 0 < d) (K B : ℝ)
    (hK : 0 < K) (hB : 0 ≤ B) (m : Fin d → ℝ) (hm : ∀ j, 0 ≤ m j)
    (hub : ∀ j, m j ≤ B * K ^ ((j.val : ℝ) / 2)) :
    (∏ j : Fin d, (m j) ^ (1 / (d : ℝ))) ≤
      B * K ^ (((d : ℝ) - 1) / 4) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∏ j : Fin d, (B * K ^ ((j.val : ℝ) / 2)) ^ (1 / (d : ℝ)) := by
      apply Finset.prod_le_prod
      · intro j hj; exact Real.rpow_nonneg (hm j) _
      · intro j hj; exact Real.rpow_le_rpow (hm j) (hub j) (by positivity)
    _ = ∏ j : Fin d, B ^ (1 / (d : ℝ)) * K ^ ((j.val : ℝ) / (2 * (d : ℝ))) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Real.mul_rpow hB (Real.rpow_nonneg hK.le _), ← Real.rpow_mul hK.le]
      congr 1
      congr 1
      field_simp
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_natCast, ← Real.rpow_mul hB, ← Real.rpow_sum_of_pos hK, exponent_sum d hd]
      have he : 1 / (d : ℝ) * (d : ℝ) = 1 := by field_simp
      rw [he, Real.rpow_one]

theorem coefficient_bound (d : ℕ) (hd : 0 < d) (K B N S : ℝ)
    (hK : 2 ≤ K) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hN : N ≤ Real.sqrt (K^2 - 1) * S)
    (hub : S ≤ B * K ^ (((d : ℝ) - 1)/4)) :
    N ≤ B * K ^ (((d : ℝ) + 3)/4) := by
  have hk0 : 0 < K := by linarith
  have hs : Real.sqrt (K^2 - 1) ≤ K := by
    rw [Real.sqrt_le_iff]
    exact ⟨hk0.le, by linarith⟩
  calc
    N ≤ Real.sqrt (K^2 - 1) * S := hN
    _ ≤ K * S := mul_le_mul_of_nonneg_right hs hS
    _ ≤ K * (B * K ^ (((d : ℝ) - 1)/4)) := mul_le_mul_of_nonneg_left hub hk0.le
    _ = B * K ^ (((d : ℝ) + 3)/4) := by
      rw [mul_left_comm]
      conv_lhs => arg 2; arg 1; rw [← Real.rpow_one K]
      rw [← Real.rpow_add hk0]
      congr 1
      congr 1
      ring

theorem root_bound (d : ℕ) (hd : 0 < d) (K C N : ℝ)
    (hK : 0 < K) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hub : N ≤ C ^ d * K ^ (((d : ℝ)+3)/4)) :
    N ^ (1/(d : ℝ)) ≤ C * K ^ (1/4 : ℝ) * K ^ (3/(4*(d : ℝ))) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ (C ^ d * K ^ (((d : ℝ)+3)/4)) ^ (1/(d : ℝ)) :=
      Real.rpow_le_rpow hN hub (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (pow_nonneg hC _) (Real.rpow_nonneg hK.le _),
        ← Real.rpow_natCast, ← Real.rpow_mul hC, ← Real.rpow_mul hK.le]
      have hc : (d : ℝ) * (1/(d : ℝ)) = 1 := by field_simp
      rw [hc, Real.rpow_one]
      have hk : ((d : ℝ)+3)/4 * (1/(d : ℝ)) = 1/4 + 3/(4*(d : ℝ)) := by
        field_simp
      rw [hk, Real.rpow_add hK, mul_assoc]

theorem residual_tendsto_one (K : ℝ) (hK : 0 < K) :
    Tendsto (fun d : ℕ => K ^ (3/(4*(d : ℝ)))) atTop (𝓝 1) := by
  have h : Tendsto (fun d : ℕ => (3:ℝ)/(4*(d : ℝ))) atTop (𝓝 0) := by
    convert tendsto_const_div_atTop_nhds_zero_nat (3/4 : ℝ) using 1
    ext d
    ring
  simpa only [Function.comp_apply, Real.rpow_zero] using
    (Real.continuous_const_rpow hK.ne').continuousAt.tendsto.comp h

theorem average_iterate (j : ℕ) (E : ℕ → ℝ)
    (h : ∀ k, E k / 3 ≤ E (k+1)) :
    E 0 / (3:ℝ)^j ≤ E j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = (E 0 / (3:ℝ)^j) / 3 := by rw [pow_succ, div_div]
      _ ≤ E j / 3 := div_le_div_of_nonneg_right ih (by norm_num)
      _ ≤ _ := h j

theorem norm_iterate (j : ℕ) (L : ℝ) (hL : 0 ≤ L) (N : ℕ → ℝ)
    (h : ∀ k, N (k+1) ≤ L * N k) :
    N j ≤ L^j * N 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ L * N j := h j
      _ ≤ L * (L^j * N 0) := mul_le_mul_of_nonneg_left ih hL
      _ = _ := by rw [pow_succ]; ring

end QuditExponentArithmetic
#print axioms QuditExponentArithmetic.mixed_product
#print axioms QuditExponentArithmetic.coefficient_bound
#print axioms QuditExponentArithmetic.root_bound
#print axioms QuditExponentArithmetic.residual_tendsto_one
#print axioms QuditExponentArithmetic.average_iterate
#print axioms QuditExponentArithmetic.norm_iterate

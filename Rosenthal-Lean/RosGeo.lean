import RosMinkowski
import Mathlib.Tactic.FieldSimp

open Finset
namespace RosGeo

variable {q C : ℝ} {b d : ℕ}

noncomputable def factor (q C : ℝ) : ℝ :=
  C ^ (1/q) * (1 / (1 - (2:ℝ)^(-(1/q))) +
    (2:ℝ)^(1-1/q) / ((2:ℝ)^(1-1/q) - 1))

private theorem rates (hq : 1 < q) :
    (2:ℝ)^(-(1/q)) < 1 ∧ 1 < (2:ℝ)^(1-1/q) := by
  have h : 0 < q := by linarith
  exact ⟨Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (one_div_pos.mpr h)),
    Real.one_lt_rpow (by norm_num) (sub_pos.mpr ((div_lt_iff₀ h).mpr (by linarith)))⟩

theorem factor_nonneg (hq : 1 < q) (hC : 0 ≤ C) : 0 ≤ factor q C :=
  mul_nonneg (Real.rpow_nonneg hC _) (add_nonneg
    (div_nonneg zero_le_one (sub_nonneg.mpr (rates hq).1.le))
    (div_nonneg (by positivity) (sub_nonneg.mpr (rates hq).2.le)))

private theorem push_power {x A t a : ℝ} (hx : 0 < x) (ha : 0 ≤ A) :
    x * (A / x ^ a)^t = A^t * x^(1 - a*t) := by
  rw [Real.div_rpow ha (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
    Real.rpow_sub hx, Real.rpow_one]
  ring

private theorem cast_power (k : ℕ) (t : ℝ) :
    ((2:ℝ)^k)^t = ((2:ℝ)^t)^k := by
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]

private theorem term (hq : 1 < q) (hC : 0 ≤ C) (d k : ℕ) :
    (2:ℝ)^k * (C * ((d:ℝ) / ((2:ℝ)^k)^(q+1) + 1 / (2:ℝ)^k)) ^ (1/q) ≤
      C^(1/q) * ((d:ℝ)^(1/q) * ((2:ℝ)^(-(1/q)))^k + ((2:ℝ)^(1-1/q))^k) := by
  have hp : 0 < q := by linarith
  have h1 : (1:ℝ)/q < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hx : 0 < (2:ℝ)^k := by positivity
  rw [Real.mul_rpow hC (by positivity), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hC _)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow
    (by positivity) (by positivity) (one_div_pos.mpr hp).le h1.le) hx.le).trans ?_
  rw [mul_add, push_power hx (by positivity),
    show (1:ℝ) - (q+1)*(1/q) = -(1/q) by field_simp, cast_power]
  have e := push_power (a := (1:ℝ)) (t := 1/q) hx (show (0:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one, Real.one_rpow, one_mul, one_mul, cast_power] at e
  rw [e]

private theorem decreasing {x : ℝ} (hx : 0 ≤ x) (hl : x < 1) (K : ℕ) :
    ∑ k ∈ range (K+1), x^k ≤ 1 / (1-x) := by
  rw [geom_sum_eq hl.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx _)) (sub_nonneg.mpr hl.le)

private theorem increasing {x A : ℝ} (hx : 1 < x) (K : ℕ) (h : x^K ≤ A) :
    ∑ k ∈ range (K+1), x^k ≤ A * (x/(x-1)) := by
  rw [geom_sum_eq hx.ne', pow_succ, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ zero_le_one).trans (mul_le_mul_of_nonneg_right h (by linarith)))
      (sub_nonneg.mpr hx.le)

theorem geometric_sum (hq : 1 < q) (hb : 0 < b) (hC : 0 ≤ C)
    (hd : (b:ℝ)^(q-1) ≤ (d:ℝ)) :
    (∑ k ∈ range (Nat.log 2 b + 1), (2:ℝ)^k *
      (C * ((d:ℝ) / ((2:ℝ)^k)^(q+1) + 1 / (2:ℝ)^k)) ^ (1/q)) ≤
      factor q C * (d:ℝ)^(1/q) := by
  have hp : 0 < q := by linarith
  have h1 : (1:ℝ)/q < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hk : (2:ℝ)^(Nat.log 2 b) ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb.ne'
  have hc : ((2:ℝ)^(1-1/q))^(Nat.log 2 b) ≤ (d:ℝ)^(1/q) := by
    rw [← cast_power]
    refine (Real.rpow_le_rpow (by positivity) hk (sub_nonneg.mpr h1.le)).trans ?_
    rw [show (1:ℝ) - 1/q = (q-1)*(1/q) by field_simp,
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hd (one_div_pos.mpr hp).le
  refine (sum_le_sum (fun k _ => term hq hC d k)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left
      (decreasing (by positivity) (rates hq).1 (Nat.log 2 b)) (by positivity))
        (increasing (rates hq).2 _ hc)) (Real.rpow_nonneg hC _)).trans ?_
  unfold factor
  exact le_of_eq (by ring)

#print axioms geometric_sum
end RosGeo

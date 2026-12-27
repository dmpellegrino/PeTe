import RosKh
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
open Real Finset

/-! Uniform exponential bound for the p-th power of one Rademacher row. -/
namespace RosMGF
open RosKh
variable {b : ℕ}

lemma moment (x : Fin b → ℝ) (hx : (∑ i, x i ^ 2) = 1) (k : ℕ) :
    (∑ ε, S x ε ^ (2*k)) ≤ (Fintype.card (Fin b → Bool) : ℝ) * 4^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine (RosKh.step k x).trans ?_
    rw [hx, mul_one]
    refine (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 2*((2:ℝ)*k+1))).trans ?_
    calc
      _ ≤ 4*((k:ℝ)+1) * ((Fintype.card (Fin b → Bool) : ℝ) * 4^k * k.factorial) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; ring

lemma series_term (x : Fin b → ℝ) (hx : (∑ i, x i ^ 2) = 1) (k : ℕ) :
    (∑ ε, (S x ε ^ 2 / 8)^k / k.factorial) ≤
      (Fintype.card (Fin b → Bool) : ℝ) * (1/2)^k := by
  have hk : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  simp only [div_pow, ← pow_mul]
  simp only [div_eq_mul_inv, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (moment x hx k)
    (by positivity : 0 ≤ ((8:ℝ)^k)⁻¹)) (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹)).trans_eq ?_
  field_simp
  rw [show (8:ℝ) = 4*2 by norm_num, mul_pow]
  ring

lemma square (x : Fin b → ℝ) (hx : (∑ i, x i ^ 2) = 1) :
    (∑ ε, exp (S x ε ^ 2 / 8)) ≤ (Fintype.card (Fin b → Bool) : ℝ) * 2 := by
  have hs (ε : Fin b → Bool) :
      HasSum (fun k : ℕ => (S x ε ^ 2 / 8)^k / k.factorial) (exp (S x ε ^ 2 / 8)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left
    (Fintype.card (Fin b → Bool) : ℝ)
  rw [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num] at hg
  exact hasSum_le (series_term x hx) (hasSum_sum (fun ε _ => hs ε)) hg

lemma sq_bound (x : Fin b → ℝ) (hx : (∑ i, x i ^ 2) = 1) (ε : Fin b → Bool) :
    S x ε ^ 2 ≤ b := by
  have h (i) : term x i ε ^ 2 = x i ^ 2 := by unfold term; split <;> ring
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => term x i ε)
  simpa only [S, h, hx, mul_one, card_univ, Fintype.card_fin] using ht

lemma cutoff {p : ℝ} (hp : 2 < p) (hb : 0 < b) (s : ℝ) (hs : s^2 ≤ b) :
    (1/16:ℝ)*(b:ℝ)^(1-p/2) * |s|^p ≤ s^2 / 16 := by
  have h0 : 0 < (b:ℝ) := by exact_mod_cast hb
  have hp' : 0 ≤ p/2-1 := by linarith
  have he : |s|^p = s^2 * (s^2)^(p/2-1) := by
    calc
      _ = (s^2)^(p/2) := by
        rw [← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _), show 2*(p/2) = p by ring]
      _ = _ := by
        conv_lhs => rw [show p/2 = 1 + (p/2-1) by ring]
        rw [rpow_add_of_nonneg (sq_nonneg _) zero_le_one hp', rpow_one]
  rw [he, ← neg_sub (p/2) 1, rpow_neg h0.le]
  have hh := rpow_le_rpow (sq_nonneg s) hs hp'
  calc
    _ ≤ (1/16:ℝ)*((b:ℝ)^(p/2-1))⁻¹ * (s^2 * (b:ℝ)^(p/2-1)) := by gcongr
    _ = _ := by
      have hpos := rpow_pos_of_pos h0 (p/2-1)
      field_simp
      ring

lemma exp_upper (u : ℝ) : exp u ≤ 1 + u * exp u := by
  have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg u) (exp_pos u).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

lemma row_bound {p t s : ℝ} (ht : 0 ≤ t) (h : t * |s|^p ≤ s^2 / 16) :
    exp (t * |s|^p) ≤ 1 + t * (|s|^(2*p) + exp (s^2 / 8)) := by
  have he : (exp (s^2 / 16))^2 = exp (s^2 / 8) := by
    rw [sq, ← exp_add]; congr 1; ring
  have hpow : |s|^(2*p) = (|s|^p)^2 := by
    rw [mul_comm (2:ℝ) p, rpow_mul (abs_nonneg _), rpow_two]
  refine (exp_upper _).trans ?_
  rw [mul_assoc, hpow, ← he]
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_left ?_ ht
  have hh := exp_le_exp.mpr h
  refine (mul_le_mul_of_nonneg_left hh (rpow_nonneg (abs_nonneg _) p)).trans ?_
  nlinarith only [sq_nonneg (|s|^p - exp (s^2 / 16)), sq_nonneg (|s|^p),
    sq_nonneg (exp (s^2 / 16))]

/-- The exponential moment bound at the critical scale for a single sign row. -/
theorem upper (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b : ℕ, 0 < b → ∀ x : Fin b → ℝ, (∑ i, x i ^ 2) = 1 →
      let t := (1/16:ℝ)*(b:ℝ)^(1-p/2)
      (∑ ε : Fin b → Bool, Real.exp (t * |RosKh.S x ε|^p)) ≤
        Fintype.card (Fin b → Bool) * Real.exp (C*t) := by
  obtain ⟨A,hA,h⟩ := RosKh.real (2*p) (by linarith)
  refine ⟨A+2, by linarith, ?_⟩
  intro b hb x hx t
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : (∑ ε, |S x ε|^(2*p)) ≤ Fintype.card (Fin b → Bool) * A := by
    simpa only [S, term, hx, one_rpow, mul_one] using h b x
  have hh := sum_le_sum (s := univ) (fun ε _ =>
    row_bound ht (cutoff hp hb (S x ε) (sq_bound x hx ε)))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← mul_sum,
    sum_add_distrib] at hh
  refine hh.trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hu (square x hx)) ht)).trans ?_
  have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((A+2)*t))
    (Nat.cast_nonneg (Fintype.card (Fin b → Bool)) : (0:ℝ) ≤ _)
  linarith only [hl]

#print axioms upper
end RosMGF

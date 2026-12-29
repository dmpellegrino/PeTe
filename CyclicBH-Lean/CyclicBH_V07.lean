import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Bohnenblust–Hille inequalities on finite cyclic groups

Lean 4.32.0 and Mathlib. All dependencies outside this file are Mathlib imports.
Main results in namespace CyclicBH:
* cyclicInteraction: interaction order at most d, all positive d.
* cyclicTotalDegree: the consequence for ordinary total degree.
* boundRoot: the d-th root of the dimension-free bound tends to one.

The proof uses fourth moments, a partition into balanced blocks, and a
circle estimate for Bernstein coefficients. The numerical leading constant
of Theorem A is outside the scope of this file.
-/


namespace CyclicBH

lemma fourth (a b : ℂ) :
    ‖a + b‖ ^ 4 ≤ ‖a‖ ^ 4 +
      4 * ‖a‖ ^ 2 * (a.re * b.re + a.im * b.im) +
      8 * ‖a‖ ^ 2 * ‖b‖ ^ 2 + 3 * ‖b‖ ^ 4 := by
  have h (z : ℂ) : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
  simp only [h, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  linarith only [sq_nonneg (a.re * b.im - a.im * b.re),
    sq_nonneg (a.re * b.re + a.im * b.im - (b.re * b.re + b.im * b.im))]

open Finset

/-- One-coordinate fourth-moment bound, with unnormalized sums. -/
theorem oneSite {ι : Type*} [Fintype ι] (a : ℂ) (b : ι → ℂ)
    (hb : ∑ i, b i = 0) :
    ∑ i, ‖a + b i‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ‖a‖ ^ 4 +
      8 * ‖a‖ ^ 2 * (∑ i, ‖b i‖ ^ 2) + 3 * (∑ i, ‖b i‖ ^ 2) ^ 2 := by
  have hr := congrArg Complex.re hb
  have hi := congrArg Complex.im hb
  rw [Complex.re_sum, Complex.zero_re] at hr
  rw [Complex.im_sum, Complex.zero_im] at hi
  have h4 : ∑ i, ‖b i‖ ^ 4 ≤ (∑ i, ‖b i‖ ^ 2) ^ 2 := by
    rw [sq (∑ i, ‖b i‖ ^ 2), sum_mul]
    apply sum_le_sum
    intro i hi'
    have h : ‖b i‖ ^ 2 ≤ ∑ j, ‖b j‖ ^ 2 :=
      single_le_sum (f := fun j => ‖b j‖ ^ 2) (fun j _ => sq_nonneg _) hi'
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖b i‖)]
  refine (sum_le_sum (s := univ) (fun i _ => fourth a (b i))).trans ?_
  simp only [sum_add_distrib, ← mul_sum, hr, hi, mul_zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul]
  linarith only [h4]

/-- After division by q² this is the normalized L² to L⁴ contraction. -/
theorem potts24 {ι : Type*} [Fintype ι] (a : ℂ) (b : ι → ℂ)
    (hb : ∑ i, b i = 0) (t : ℝ) (ht : 4 * t ^ 2 ≤ 1)
    (hq : 3 * (Fintype.card ι : ℝ) * t ^ 4 ≤ 1) :
    (Fintype.card ι : ℝ) * (∑ i, ‖a + (t : ℂ) * b i‖ ^ 4) ≤
      ((Fintype.card ι : ℝ) * ‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) ^ 2 := by
  have h := oneSite a (fun i => (t : ℂ) * b i) (by rw [← mul_sum, hb, mul_zero])
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← mul_sum] at h
  have hn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ i, ‖b i‖ ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left h hn).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ht
    (mul_nonneg (mul_nonneg hn (sq_nonneg ‖a‖)) hs),
    mul_le_mul_of_nonneg_right hq (sq_nonneg (∑ i, ‖b i‖ ^ 2))]

end CyclicBH

namespace CyclicBH
open Finset

noncomputable def mean {X : Type} [Fintype X] (f : X → ℂ) : ℂ :=
  (∑ x, f x) / (Fintype.card X : ℂ)

noncomputable def noise {X : Type} [Fintype X] (t : ℝ) (f : X → ℂ) : X → ℂ :=
  fun x => mean f + (t : ℂ) * (f x - mean f)

lemma sum_center {X : Type} [Fintype X] [Nonempty X] (f : X → ℂ) :
    ∑ x, (f x - mean f) = 0 := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean,
    mul_div_cancel₀ _ hn, sub_self]

lemma centered_energy {X : Type} [Fintype X] (a : ℂ) (b : X → ℂ)
    (hb : ∑ x, b x = 0) :
    ∑ x, ‖a + b x‖ ^ 2 = (Fintype.card X : ℝ) * ‖a‖ ^ 2 + ∑ x, ‖b x‖ ^ 2 := by
  have hr := congrArg Complex.re hb
  have hi := congrArg Complex.im hb
  rw [Complex.re_sum, Complex.zero_re] at hr
  rw [Complex.im_sum, Complex.zero_im] at hi
  have he (z : ℂ) : ‖a + z‖ ^ 2 = ‖a‖ ^ 2 + ‖z‖ ^ 2 +
      2 * (a.re * z.re + a.im * z.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp only [he, sum_add_distrib, ← mul_sum, hr, hi, mul_zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul]

theorem noise24 {X : Type} [Fintype X] [Nonempty X] (t : ℝ)
    (ht : 4 * t ^ 2 ≤ 1) (hq : 3 * (Fintype.card X : ℝ) * t ^ 4 ≤ 1) (f : X → ℂ) :
    (Fintype.card X : ℝ) * (∑ x, ‖noise t f x‖ ^ 4) ≤ (∑ x, ‖f x‖ ^ 2) ^ 2 := by
  have h := potts24 (mean f) (fun x => f x - mean f) (sum_center f) t ht hq
  rw [← centered_energy (mean f) (fun x => f x - mean f) (sum_center f)] at h
  simpa only [noise, add_sub_cancel] using h

end CyclicBH

namespace CyclicBH
open Finset

lemma mixed {X Y : Type} [Fintype X] [Fintype Y] (u : X → Y → ℝ) (A : X → ℝ)
    (n : ℝ) (hn : 0 ≤ n) (h : ∀ x, n * (∑ y, u x y ^ 2) ≤ A x ^ 2)
    (ha : ∀ x, 0 ≤ A x) :
    n * (∑ y, (∑ x, u x y) ^ 2) ≤ (∑ x, A x) ^ 2 := by
  have cross (i j : X) : n * (∑ y, u i y * u j y) ≤ A i * A j := by
    have hs : (n * (∑ y, u i y * u j y)) ^ 2 ≤ (A i * A j) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ (u i) (u j))
        (sq_nonneg n)).trans ?_
      rw [sq n, mul_mul_mul_comm]
      exact mul_le_mul (h i) (h j)
        (mul_nonneg hn (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
    nlinarith only [hs, mul_nonneg (ha i) (ha j)]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  simpa only [mul_sum] using cross j i

end CyclicBH
namespace CyclicBH
open Finset
variable {X : Type} [Fintype X] [Nonempty X]

noncomputable def cube (t : ℝ) : (n : ℕ) → ((Fin n → X) → ℂ) → (Fin n → X) → ℂ
  | 0, f => f
  | n+1, f => fun z =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    noise t (fun x => cube t n (fun y => f (e (x,y))) (e.symm z).2) (e.symm z).1

theorem tensor24 (t : ℝ) (ht : 4 * t ^ 2 ≤ 1)
    (hq : 3 * (Fintype.card X : ℝ) * t ^ 4 ≤ 1)
    (n : ℕ) (f : (Fin n → X) → ℂ) :
    (Fintype.card (Fin n → X) : ℝ) * (∑ x, ‖cube t n f x‖ ^ 4) ≤
      (∑ x, ‖f x‖ ^ 2) ^ 2 := by
  induction n with
  | zero =>
    simp [cube, ← pow_mul]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    let g := fun (x : X) (y : Fin n → X) => f (e (x,y))
    let v := fun (x : X) => cube t n (g x)
    have hm := mixed (fun x y => ‖v x y‖ ^ 2) (fun x => ∑ y, ‖g x y‖ ^ 2)
      (Fintype.card (Fin n → X) : ℝ) (Nat.cast_nonneg _)
      (fun x => by simpa only [← pow_mul, show 2 * 2 = (4 : ℕ) by decide] using ih (g x))
      (fun x => sum_nonneg fun _ _ => sq_nonneg _)
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
        ← e.sum_comp (fun z => ‖cube t (n+1) f z‖ ^ 4),
        ← e.sum_comp (fun z => ‖f z‖ ^ 2), Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cube, e, Equiv.symm_apply_apply]
    rw [sum_comm, mul_comm (Fintype.card X : ℝ), mul_assoc, mul_sum (a := (Fintype.card X : ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun y _ => noise24 t ht hq (fun x => v x y)) (Nat.cast_nonneg _)) hm

end CyclicBH

namespace CyclicBH
open Finset

theorem momentHolder {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (m : ℕ) :
    (∑ i, u i ^ 2) ^ (m + 2) ≤
    (∑ i, u i ^ (2 * (m : ℝ) / (m + 1))) ^ (m + 1) * (∑ i, u i ^ 4) := by
  have hc : Real.HolderConjugate (((m : ℝ) + 2) / (m + 1)) (m + 2) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · field_simp
      ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (f := fun i => u i ^ (2 * (m : ℝ) / (m + 2)))
    (g := fun i => u i ^ (4 / ((m : ℝ) + 2))) hc
    (fun i _ => Real.rpow_nonneg (hu i) _) (fun i _ => Real.rpow_nonneg (hu i) _)
  have e (i : ι) : u i ^ (2 * (m : ℝ) / (m + 2)) * u i ^ (4 / ((m : ℝ) + 2)) = u i ^ 2 := by
    rw [← Real.rpow_add_of_nonneg (hu i) (by positivity) (by positivity),
      show 2 * (m : ℝ) / (m + 2) + 4 / (m + 2) = ((2 : ℕ) : ℝ) by push_cast; field_simp; ring,
      Real.rpow_natCast]
  have e' (i : ι) : (u i ^ (2 * (m : ℝ) / (m + 2))) ^ (((m : ℝ) + 2) / (m + 1)) =
      u i ^ (2 * (m : ℝ) / (m + 1)) := by
    rw [← Real.rpow_mul (hu i)]
    congr 1
    field_simp
  have e'' (i : ι) : (u i ^ (4 / ((m : ℝ) + 2))) ^ ((m : ℝ) + 2) = u i ^ 4 := by
    rw [← Real.rpow_mul (hu i), div_mul_cancel₀ _ (by positivity),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [e, e', e''] at h
  refine (pow_le_pow_left₀ (sum_nonneg (fun i _ => sq_nonneg _)) h (m + 2)).trans_eq ?_
  have hs : 0 ≤ ∑ i, u i ^ (2 * (m : ℝ) / (m + 1)) := sum_nonneg (fun i _ => Real.rpow_nonneg (hu i) _)
  have ht : 0 ≤ ∑ i, u i ^ 4 := sum_nonneg (fun i _ => by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hs, ← Real.rpow_mul_natCast ht,
    show 1 / (((m : ℝ) + 2) / (m + 1)) * ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) by
      push_cast; field_simp,
    show 1 / ((m : ℝ) + 2) * ((m + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp,
    Real.rpow_natCast, Real.rpow_one]

/-- For positive m and nonempty domain, the moment form of
‖u‖₂ ≤ K^(2/m) ‖u‖_{2m/(m+1)} with uniform probability. -/
theorem momentInterpolation {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (m : ℕ) (hm : 0 < m) (K : ℝ)
    (h : (Fintype.card ι : ℝ) * (∑ i, u i ^ 4) ≤ K ^ 4 * (∑ i, u i ^ 2) ^ 2) :
    (Fintype.card ι : ℝ) * (∑ i, u i ^ 2) ^ m ≤
    K ^ 4 * (∑ i, u i ^ (2 * (m : ℝ) / (m + 1))) ^ (m + 1) := by
  have hs : 0 ≤ ∑ i, u i ^ (2 * (m : ℝ) / (m + 1)) := sum_nonneg (fun i _ => Real.rpow_nonneg (hu i) _)
  have ht : 0 ≤ ∑ i, u i ^ 2 := sum_nonneg (fun i _ => sq_nonneg _)
  rcases ht.eq_or_lt with ht' | ht'
  · rw [← ht', zero_pow hm.ne', mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
  have h₁ := mul_le_mul_of_nonneg_left (momentHolder u hu m) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  rw [pow_add] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h (pow_nonneg hs (m + 1))
  linarith only [h₁, h₂]

end CyclicBH
namespace CyclicBH
variable {X : Type} [Fintype X]
lemma noise_scale (t : ℝ) (f : X → ℂ) (c : ℂ) (x : X) :
    noise t (fun y => c * f y) x = c * noise t f x := by
  simp only [noise, mean, ← Finset.mul_sum, div_eq_mul_inv]
  ring

theorem cube_product (t : ℝ) (n : ℕ) (f : Fin n → X → ℂ) (z : Fin n → X) (c : ℂ) :
    cube t n (fun y => c * ∏ i, f i (y i)) z = c * ∏ i, noise t (f i) (z i) := by
  induction n generalizing c with
  | zero => simp [cube]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective z
    simp only [cube, e, Equiv.symm_apply_apply, Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
    simp_rw [ih (fun i => f i.succ) y]
    simp only [noise, mean, ← Finset.sum_mul, ← Finset.mul_sum, div_eq_mul_inv]
    ring
end CyclicBH

namespace CyclicBH
open Finset
theorem cube_mode {X : Type} [Fintype X] [Nonempty X] (t : ℝ) (n : ℕ)
    (s : Finset (Fin n)) (f : Fin n → X → ℂ)
    (hm : ∀ i ∈ s, mean (f i) = 0) (hc : ∀ i ∉ s, ∀ x, f i x = 1)
    (z : Fin n → X) :
    cube t n (fun y => ∏ i, f i (y i)) z =
      (t : ℂ) ^ s.card * ∏ i, f i (z i) := by
  have h := cube_product t n f z 1
  simp only [one_mul] at h
  rw [h]
  have he (i : Fin n) : noise t (f i) (z i) =
      (if i ∈ s then (t : ℂ) else 1) * f i (z i) := by
    by_cases hi : i ∈ s
    · simp [noise, hi, hm i hi]
    · have h1 : mean (f i) = 1 := by
        have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [mean, hc i hi, hn]
      simp [noise, hi, h1, hc i hi]
  simp_rw [he]
  rw [prod_mul_distrib, ← prod_filter]
  simp
end CyclicBH

namespace CyclicBH
open Finset

lemma noise_sum_scale {X I : Type} [Fintype X] [Fintype I] (t : ℝ) (a : I → ℂ)
    (f : I → X → ℂ) (z : X) :
    noise t (fun y => ∑ i, a i * f i y) z = ∑ i, a i * noise t (f i) z := by
  have h : mean (fun y => ∑ i, a i * f i y) = ∑ i, a i * mean (f i) := by
    unfold mean
    rw [sum_comm, sum_div]
    exact sum_congr rfl (fun i _ => by rw [← mul_sum, mul_div_assoc])
  simp only [noise, h, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem cube_sum_scale {X I : Type} [Fintype X] [Fintype I] (t : ℝ) (n : ℕ)
    (a : I → ℂ) (f : I → (Fin n → X) → ℂ) (z : Fin n → X) :
    cube t n (fun y => ∑ i, a i * f i y) z = ∑ i, a i * cube t n (f i) z := by
  induction n with
  | zero => simp only [cube]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
    let g := fun i (x : X) => cube t n (fun y => f i (e (x,y))) (e.symm z).2
    simp only [cube]
    have h (x : X) := ih (fun i y => f i (e (x,y))) (e.symm z).2
    simp only [e] at h
    simp_rw [h]
    exact noise_sum_scale t a g (e.symm z).1

end CyclicBH

namespace CyclicBH
open scoped ComplexConjugate
open Finset

lemma energy {Y I : Type} [Fintype Y] [Fintype I] (f : I → Y → ℂ)
    (ho : ∀ i j, i ≠ j → ∑ y, f i y * conj (f j y) = 0) (a : I → ℂ) :
    ∑ y, ‖∑ i, a i * f i y‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 * ∑ y, ‖f i y‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj,
    map_sum, map_mul]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_eq_single i]
  · apply sum_congr rfl
    intro y _
    ring
  · intro j _ hji
    have h := ho j i hji
    calc
      _ = (a j * conj (a i)) * ∑ y, f j y * conj (f i y) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        ring
      _ = 0 := by rw [h, mul_zero]
  · simp

end CyclicBH
namespace CyclicBH
open scoped ComplexConjugate
theorem prodOrth {X : Type} [Fintype X] {n : ℕ} (f g : Fin n → X → ℂ)
    (h : ∃ i, ∑ x, f i x * conj (g i x) = 0) :
    ∑ y : Fin n → X, (∏ i, f i (y i)) * conj (∏ i, g i (y i)) = 0 := by
  obtain ⟨i, hi⟩ := h
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : X) => f i x * conj (g i x))]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi
end CyclicBH
namespace CyclicBH
open scoped ComplexConjugate
open Finset
variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] {n : ℕ}

theorem lowFourth (R : ℝ) (hr : 1 ≤ R)
    (ht : 4 * (R⁻¹) ^ 2 ≤ 1) (hq : 3 * (Fintype.card X : ℝ) * (R⁻¹) ^ 4 ≤ 1)
    (k : ℕ) (d : I → ℕ) (hd : ∀ i, d i ≤ k)
    (f : I → (Fin n → X) → ℂ)
    (ho : ∀ i j, i ≠ j → ∑ y, f i y * conj (f j y) = 0)
    (he : ∀ i z, cube R⁻¹ n (f i) z = (↑(R⁻¹) : ℂ) ^ d i * f i z)
    (a : I → ℂ) :
    (Fintype.card (Fin n → X) : ℝ) * (∑ y, ‖∑ i, a i * f i y‖ ^ 4) ≤
      (R ^ k) ^ 4 * (∑ y, ‖∑ i, a i * f i y‖ ^ 2) ^ 2 := by
  have hp : 0 < R := by linarith
  have hn : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  let b := fun i => (R : ℂ) ^ d i * a i
  have hc (z : Fin n → X) :
      cube R⁻¹ n (fun y => ∑ i, b i * f i y) z = ∑ i, a i * f i z := by
    rw [cube_sum_scale]
    apply sum_congr rfl
    intro i _
    rw [he, Complex.ofReal_inv, inv_pow]
    dsimp [b]
    field_simp
  have H := tensor24 R⁻¹ ht hq n (fun y => ∑ i, b i * f i y)
  simp_rw [hc] at H
  refine H.trans ?_
  rw [energy f ho b, energy f ho a, show (R ^ k) ^ 4 = ((R ^ k) ^ 2) ^ 2 by ring,
      ← mul_pow, mul_sum]
  apply pow_le_pow_left₀ (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i _
  simp only [b, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, mul_pow]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg hp.le _) (pow_le_pow_right₀ hr (hd i)) 2)
    (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
end CyclicBH
namespace CyclicBH
open scoped ComplexConjugate

/-- Uniform Lp to L2 bound for sums of orthogonal product modes of order at most k.
Both sides are raised to 2m and the uniform denominators cleared. -/
theorem lowInteraction {X I : Type} [Fintype X] [Nonempty X] [Fintype I]
    {n : ℕ} (k m : ℕ) (hm : 0 < m) (s : I → Finset (Fin n))
    (hd : ∀ i, (s i).card ≤ k) (u : I → Fin n → X → ℂ)
    (hz : ∀ i j, j ∈ s i → mean (u i j) = 0)
    (hc : ∀ i j, j ∉ s i → ∀ x, u i j x = 1)
    (ho : ∀ i j, i ≠ j → ∃ r, ∑ x, u i r x * conj (u j r x) = 0)
    (a : I → ℂ) :
    let F := fun y : Fin n → X => ∑ i, a i * ∏ j, u i j (y j)
    (Fintype.card (Fin n → X) : ℝ) * (∑ y, ‖F y‖ ^ 2) ^ m ≤
      (((Fintype.card X : ℝ) + 2) ^ k) ^ 4 *
        (∑ y, ‖F y‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (m + 1) := by
  let q : ℝ := Fintype.card X
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hp : 0 < q + 2 := by linarith
  have h2 : 4 ≤ (q+2)^2 := by nlinarith
  have h4 : 3*q ≤ (q+2)^4 := by
    nlinarith [sq_nonneg ((q+2)^2 - 2), sq_nonneg q]
  have ht : 4 * ((q+2)⁻¹)^2 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp _), one_mul]
    exact h2
  have hv : 3*q * ((q+2)⁻¹)^4 ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hp _), one_mul]
    exact h4
  intro F
  apply momentInterpolation (fun y => ‖F y‖) (fun y => norm_nonneg _) m hm
  exact lowFourth (q+2) (by linarith) ht hv k (fun i => (s i).card) hd
    (fun i y => ∏ j, u i j (y j)) (fun i j hij => prodOrth _ _ (ho i j hij))
    (fun i => cube_mode _ n (s i) (u i) (hz i) (hc i)) a
end CyclicBH

namespace CyclicBH
open scoped ComplexConjugate
variable {G : Type} [AddGroup G] [Fintype G]

lemma characterZero (f : G → ℂ) (hf : ∀ x y, f (x+y) = f x * f y)
    (hne : f ≠ 1) : ∑ x, f x = 0 := by
  by_contra h
  apply hne
  funext x
  apply mul_right_cancel₀ h
  rw [Finset.mul_sum, Pi.one_apply, one_mul]
  simp_rw [← hf]
  exact Equiv.sum_comp (Equiv.addLeft x) f

theorem characterBound {I : Type} [Fintype I] {n : ℕ}
    (k m : ℕ) (hm : 0 < m) (u : I → Fin n → G → ℂ)
    (hu : Function.Injective u)
    (ha : ∀ i j x y, u i j (x+y) = u i j x * u i j y)
    (hn : ∀ i j x, ‖u i j x‖ = 1)
    (hd : ∀ i, Set.ncard {j | u i j ≠ 1} ≤ k)
    (a : I → ℂ) :
    let F := fun y : Fin n → G => ∑ i, a i * ∏ j, u i j (y j)
    (Fintype.card (Fin n → G) : ℝ) * (∑ y, ‖F y‖ ^ 2) ^ m ≤
      (((Fintype.card G : ℝ) + 2) ^ k) ^ 4 *
        (∑ y, ‖F y‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (m + 1) := by
  classical
  let s := fun i => Finset.univ.filter fun j => u i j ≠ 1
  apply lowInteraction k m hm s _ u _ _ _ a
  · intro i
    have h : {j | u i j ≠ 1} = (s i : Set (Fin n)) := by ext; simp [s]
    simpa only [h, Set.ncard_coe_finset] using hd i
  · intro i j hj
    have h : u i j ≠ 1 := (Finset.mem_filter.mp hj).2
    simp [mean, characterZero _ (ha i j) h]
  · intro i j hj x
    simp [s] at hj
    rw [hj, Pi.one_apply]
  · intro i l hil
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hu.ne hil)
    refine ⟨j, characterZero (fun x => u i j x * conj (u l j x)) ?_ ?_⟩
    · intro x y
      simp only [ha, map_mul]
      ring
    · intro h
      apply hj
      funext x
      have hx := congrFun h x
      change u i j x * conj (u l j x) = 1 at hx
      have h1 : u l j x * conj (u l j x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      calc
        _ = u i j x * (u l j x * conj (u l j x)) := by rw [h1, mul_one]
        _ = u l j x * (u i j x * conj (u l j x)) := by ring
        _ = _ := by rw [hx, mul_one]
end CyclicBH

namespace CyclicBH
open Finset

lemma wHolder {I Y : Type} [Fintype I] [Fintype Y] (w L : I → ℝ) (f : I → Y → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hl : ∀ i, 0 < L i)
    (hf : ∀ i y, 0 ≤ f i y) (hb : ∀ i, ∑ y, f i y ≤ L i) :
    (∑ y, ∏ i, (f i y) ^ (w i)) ≤ ∏ i, L i ^ (w i) := by
  have hp : 0 < ∏ i, L i ^ w i :=
    prod_pos (fun i _ => Real.rpow_pos_of_pos (hl i) _)
  apply (div_le_one hp).mp
  rw [sum_div]
  calc
    _ ≤ ∑ y, ∑ i, w i * (f i y / L i) := by
      apply sum_le_sum
      intro y _
      rw [← prod_div_distrib]
      simp_rw [← Real.div_rpow (hf _ y) (hl _).le]
      exact Real.geom_mean_le_arith_mean_weighted univ w (fun i => f i y / L i)
        (fun i _ => hw i) hs (fun i _ => div_nonneg (hf i y) (hl i).le)
    _ = ∑ i, w i * ((∑ y, f i y) / L i) := by
      rw [sum_comm]
      simp only [← mul_sum, ← sum_div]
    _ ≤ ∑ i, w i := by
      apply sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (hw i) ((div_le_one (hl i)).mpr (hb i))
    _ = 1 := hs

end CyclicBH

namespace CyclicBH
open Finset

noncomputable def row {X Y : Type} [Fintype Y] [DecidableEq X] (p : Y → X)
    (b : Y → ℝ) (x : X) : ℝ := ∑ y, if p y = x then b y ^ 2 else 0

lemma row_nonneg {X Y : Type} [Fintype Y] [DecidableEq X] (p : Y → X) (b : Y → ℝ)
    (x : X) : 0 ≤ row p b x := by
  unfold row
  apply sum_nonneg
  intro i _
  split <;> positivity

lemma row_pos {X Y : Type} [Fintype Y] [DecidableEq X] (p : Y → X) (b : Y → ℝ)
    (y : Y) (h : b y ≠ 0) : 0 < row p b (p y) := by
  unfold row
  apply sum_pos'
  · intro i _
    split <;> positivity
  · exact ⟨y, mem_univ y, by rw [if_pos rfl]; positivity⟩

lemma row_sum {X Y : Type} [Fintype Y] [Fintype X] [DecidableEq X]
    (p : Y → X) (b : Y → ℝ) (m : ℝ) (hm : 0 < m) :
    ∑ y, b y ^ 2 / (row p b (p y)) ^ (1 / (m+1)) =
      ∑ x, (row p b x) ^ (m / (m+1)) := by
  have hr (x : X) : row p b x ^ (m / (m+1)) =
      row p b x / row p b x ^ (1 / (m+1)) := by
    rcases (row_nonneg p b x).eq_or_lt with hx | hx
    · rw [← hx, Real.zero_rpow (by positivity : m / (m+1) ≠ 0), zero_div]
    · rw [show m / (m+1) = 1 - 1 / (m+1) by field_simp; ring,
        Real.rpow_sub hx, Real.rpow_one]
  simp_rw [hr]
  unfold row
  simp_rw [sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp [ite_div]

end CyclicBH
namespace CyclicBH
lemma blockPoint {I : Type} [Fintype I] [Nonempty I] (v : I → ℝ) (b : ℝ) (hm : ∀ i, 0 < v i) (hb : 0 ≤ b)
    (r : I → ℝ) (hr : b ≠ 0 → ∀ i, 0 < r i) (hn : ∀ i, 0 ≤ r i) :
    b ^ (2 * (∑ i, v i) / ((∑ i, v i) + 1)) ≤
    (∏ i, (r i) ^ (v i / (v i+1))) ^ (1 / ((∑ i, v i) + 1)) *
    ∏ i, (b ^ 2 / (r i) ^ (1 / (v i+1))) ^ (v i / ((∑ i, v i) + 1)) := by
  let d : ℝ := (∑ i, v i) + 1
  have hv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  by_cases h : b = 0
  · subst b
    rw [Real.zero_rpow (by positivity)]
    exact mul_nonneg (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hn i) _)) _)
      (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hn i) _)) _))
  have key (i : I) :
      (r i ^ (v i / (v i+1))) ^ (1 / d) * (b ^ 2 / r i ^ (1 / (v i+1))) ^ (v i / d) =
      (b ^ 2) ^ (v i / d) := by
    rw [Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg (hn i) _),
      ← Real.rpow_mul (hn i), ← Real.rpow_mul (hn i),
      show v i / (v i+1) * (1/d) = 1 / (v i+1) * (v i/d) by ring]
    exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hr h i) _).ne'
  rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (hn i) _),
      ← Finset.prod_mul_distrib]
  simp only [show (∑ i, v i) + 1 = d by rfl, key]
  rw [← Real.rpow_sum_of_pos (sq_pos_of_ne_zero h), ← Finset.sum_div,
      ← Real.rpow_natCast_mul hb]
  apply le_of_eq
  congr 1
  push_cast
  unfold d
  ring
end CyclicBH

namespace CyclicBH
open Finset
variable {I : Type} {X : I → Type} [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

omit [∀ i, DecidableEq (X i)] in
lemma blockWeights (v : I → ℝ) (hm : ∀ i, 0 < v i)
    (A : (i : I) → X i → ℝ) (C : I → ((i : I) → X i) → ℝ)
    (ha : ∀ i x, 0 ≤ A i x) (hc : ∀ i y, 0 ≤ C i y)
    (M : ℝ) (hM : 0 < M)
    (hA : ∀ i, ∑ x, A i x ≤ M ^ (2*v i/(v i+1)))
    (hC : ∀ i, ∑ y, C i y ≤ M ^ (2*v i/(v i+1))) :
    (∑ y : (i : I) → X i, (∏ i, A i (y i)) ^ (1 / ((∑ i, v i)+1)) *
       ∏ i, C i y ^ (v i / ((∑ i, v i)+1))) ≤
       M ^ (2 * (∑ i, v i) / ((∑ i, v i)+1)) := by
  classical
  let D := (∑ i, v i)+1
  have hv : 0 < ∑ i, v i := sum_pos (fun i _ => hm i) univ_nonempty
  have hp : 0 < D := by unfold D; positivity
  let B := fun i => M ^ (2*v i/(v i+1))
  have hb (i) : 0 < B i := Real.rpow_pos_of_pos hM _
  let w : Option I → ℝ := fun i => i.elim (1/D) (fun i => v i/D)
  let L : Option I → ℝ := fun i => i.elim ((∏ i, B i)) B
  let f : Option I → ((i : I) → X i) → ℝ := fun i => i.elim (fun y => ∏ j, A j (y j)) C
  have hw (i) : 0 ≤ w i := by
    cases i with
    | none => exact div_nonneg zero_le_one hp.le
    | some j => exact div_nonneg (hm j).le hp.le
  have hs : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Option.elim]
    rw [← sum_div]
    field_simp
    unfold D
    ring
  have hl (i) : 0 < L i := by
    cases i with
    | none => exact prod_pos fun j _ => hb j
    | some j => exact hb j
  have hf (i y) : 0 ≤ f i y := by
    cases i with
    | none => exact prod_nonneg fun j _ => ha j _
    | some i => exact hc i y
  have hsum (i) : ∑ y, f i y ≤ L i := by
    cases i with
    | some i => exact hC i
    | none =>
      change (∑ y : (i : I) → X i, ∏ j, A j (y j)) ≤ (∏ i, B i)
      rw [← Fintype.prod_sum (κ := X) A]
      exact
        (prod_le_prod (s := univ) (f := fun j => ∑ x, A j x) (g := B)
          (fun j _ => sum_nonneg fun x _ => ha j x) (fun j _ => hA j))
  have H := wHolder w L f hw hs hl hf hsum
  simp only [Fintype.prod_option, L, f, w, Option.elim] at H
  refine H.trans_eq ?_
  rw [← Real.finsetProd_rpow _ _ (fun i _ => (hb i).le), ← prod_mul_distrib]
  have key (i : I) : B i ^ (1/D) * B i ^ (v i/D) = M ^ (2*v i/D) := by
    rw [← Real.rpow_add (hb i), ← Real.rpow_mul hM.le]
    congr 1
    have hi := hm i
    field_simp
    ring
  simp_rw [key]
  rw [← Real.rpow_sum_of_pos hM, ← sum_div, ← mul_sum]

/-- Blei for a partition into blocks of arbitrary positive sizes. -/
theorem bleiBlocks (v : I → ℝ) (hm : ∀ i, 0 < v i) (b : ((i : I) → X i) → ℝ)
    (hb : ∀ y, 0 ≤ b y) (M : ℝ) (hM : 0 < M)
    (h : ∀ i : I, ∑ x, row (fun y : (i : I) → X i => y i) b x ^ (v i / (v i+1)) ≤
       M ^ (2*v i/(v i+1))) :
    (∑ y, b y ^ (2 * (∑ i, v i) / ((∑ i, v i)+1))) ≤
       M ^ (2 * (∑ i, v i) / ((∑ i, v i)+1)) := by
  let p := fun (i : I) (y : (i : I) → X i) => y i
  let A := fun i x => row (p i) b x ^ (v i/(v i+1))
  let C := fun i y => b y ^ 2 / row (p i) b (p i y) ^ (1/(v i+1))
  have ha (i x) : 0 ≤ A i x := Real.rpow_nonneg (row_nonneg _ _ _) _
  have hc (i y) : 0 ≤ C i y :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg (row_nonneg _ _ _) _)
  have hs (i) : ∑ y, C i y ≤ M ^ (2*v i/(v i+1)) := (row_sum (p i) b (v i) (hm i)).trans_le (h i)
  refine le_trans (sum_le_sum ?_) (blockWeights v hm A C ha hc M hM h hs)
  intro y _
  exact blockPoint v (b y) hm (hb y) (fun i => row (p i) b (p i y))
    (fun hy i => row_pos (p i) b y hy) (fun i => row_nonneg _ _ _)
end CyclicBH

namespace CyclicBH
open Finset

lemma mixtureBound {X : Type} {n : ℕ} (x y : Fin n → X) (t M : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (f : (Fin n → X) → ℂ) (hf : ∀ z, ‖f z‖ ≤ M) :
    ‖∑ e : Fin n → Bool, (↑(∏ j, if e j then t else 1-t) : ℂ) *
      f (fun j => if e j then x j else y j)‖ ≤ M := by
  let w := fun e : Fin n → Bool => ∏ j, if e j then t else 1-t
  have hw (e : Fin n → Bool) : 0 ≤ w e := by
    apply prod_nonneg
    intro j _
    split
    · exact ht
    · exact sub_nonneg.mpr ht'
  have hs : ∑ e, w e = 1 := by
    unfold w
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then t else 1-t)]
    simp
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ e, w e * M := by
      apply sum_le_sum
      intro e _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw e)]
      exact mul_le_mul_of_nonneg_left (hf _) (hw e)
    _ = M := by rw [← sum_mul, hs, one_mul]

end CyclicBH

namespace CyclicBH
open Finset

lemma mixFactor {X : Type} {n : ℕ} (x y : Fin n → X) (t : ℝ) (f : Fin n → X → ℂ) :
    (∑ e : Fin n → Bool, (↑(∏ j, if e j then t else 1-t) : ℂ) *
      ∏ j, f j (if e j then x j else y j)) =
    ∏ j, ((t : ℂ) * f j (x j) + (1-(t : ℂ)) * f j (y j)) := by
  simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_prod, prod_mul_distrib] using
    (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun j b =>
      (↑(if b then t else 1-t) : ℂ) * f j (if b then x j else y j))).symm

end CyclicBH
namespace CyclicBH
lemma segmentExpand {D : Type} [DecidableEq D] (s : Finset D) (x y : D → ℂ) (t : ℂ) :
    (∏ j ∈ s, (t * x j + (1-t) * y j)) =
    ∑ a ∈ s.powerset, (t ^ a.card * (1-t) ^ (s.card - a.card)) *
      ((∏ j ∈ a, x j) * ∏ j ∈ s \ a, y j) := by
  rw [Finset.prod_add (fun j => t * x j) (fun j => (1-t) * y j)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ha)]
  ring
end CyclicBH
namespace CyclicBH
open Finset
variable {X I : Type} [Fintype I] {n : ℕ}

theorem segmentBound (x y : Fin n → X) (t M : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (a : I → ℂ) (u : I → Fin n → X → ℂ)
    (hf : ∀ z : Fin n → X, ‖∑ i, a i * ∏ j, u i j (z j)‖ ≤ M) :
    ‖∑ i, a i * ∏ j, ((t : ℂ) * u i j (x j) + (1-(t : ℂ)) * u i j (y j))‖ ≤ M := by
  have H := mixtureBound x y t M ht ht' (fun z => ∑ i, a i * ∏ j, u i j (z j)) hf
  simp only [mul_sum] at H
  rw [sum_comm] at H
  refine le_trans (le_of_eq (congrArg norm ?_)) H
  apply sum_congr rfl
  intro i _
  rw [← mixFactor x y t (u i), mul_sum]
  apply sum_congr rfl
  intro e _
  ring

noncomputable def bern (d m : ℕ) (t : ℂ) := t^m * (1-t)^(d-m)

noncomputable def pad (d k l m : ℕ) : ℂ :=
  ∑ r ∈ range (d-k+1), if m = l+r then ((d-k).choose r : ℂ) else 0

lemma padIdentity {d k l : ℕ} (hk : k ≤ d) (hl : l ≤ k) (t : ℂ) :
    ∑ m ∈ range (d+1), bern d m t * pad d k l m = bern k l t := by
  simp only [pad, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have h : (t+(1-t))^(d-k) = 1 := by rw [show t+(1-t) = 1 by ring, one_pow]
  conv => rhs; rw [← mul_one (bern k l t), ← h, add_pow, mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [mem_range] at hr
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  unfold bern
  rw [show d-(l+r) = (k-l)+(d-k-r) by omega, pow_add, pow_add]
  ring

noncomputable def mixedCoeff (d : ℕ) (s : Finset (Fin n)) (u v : Fin n → ℂ) (m : ℕ) :=
  ∑ A ∈ s.powerset, pad d s.card A.card m * ((∏ j ∈ A, u j) * ∏ j ∈ s \ A, v j)

lemma paddedSegment (d : ℕ) (s : Finset (Fin n)) (hs : s.card ≤ d)
    (u v : Fin n → ℂ) (t : ℂ) :
    (∑ m ∈ range (d+1), bern d m t * mixedCoeff d s u v m) =
    ∏ j ∈ s, (t * u j + (1-t)*v j) := by
  rw [segmentExpand]
  simp only [mixedCoeff, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  simp_rw [← mul_assoc, ← sum_mul]
  rw [padIdentity hs (card_le_card (mem_powerset.mp hA))]
  rfl

/-- The coefficient includes the binomial factor of the Bernstein basis. -/
noncomputable def polar (d : ℕ) (s : I → Finset (Fin n)) (a : I → ℂ)
    (u : I → Fin n → X → ℂ) (x y : Fin n → X) (m : ℕ) :=
  ∑ i, a i * mixedCoeff d (s i) (fun j => u i j (x j)) (fun j => u i j (y j)) m

theorem polarSegment (d : ℕ) (s : I → Finset (Fin n)) (a : I → ℂ)
    (u : I → Fin n → X → ℂ) (hd : ∀ i, (s i).card ≤ d)
    (hc : ∀ i j, j ∉ s i → ∀ z, u i j z = 1)
    (M : ℝ) (hf : ∀ z : Fin n → X, ‖∑ i, a i * ∏ j, u i j (z j)‖ ≤ M)
    (x y : Fin n → X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖∑ m ∈ range (d+1), bern d m t * polar d s a u x y m‖ ≤ M := by
  refine le_trans (le_of_eq (congrArg norm ?_)) (segmentBound x y t M ht ht' a u hf)
  simp only [polar, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (bern d _ _) (a i), ← mul_sum]
  rw [paddedSegment _ _ (hd i)]
  congr 1
  apply prod_subset (subset_univ _)
  intro j _ hj
  rw [hc i j hj, hc i j hj]
  ring
end CyclicBH

namespace CyclicBH
open Finset
lemma padClosed (d k l m : ℕ) :
    pad d k l m = if l ≤ m then ((d-k).choose (m-l) : ℂ) else 0 := by
  unfold pad
  by_cases h : l ≤ m
  · rw [if_pos h, sum_congr (s₂ := range (d-k+1)) rfl
        (g := fun r => if r = m-l then ((d-k).choose r : ℂ) else 0)
        (fun r _ => by simp only [show m = l+r ↔ r = m-l by omega])]
    rw [sum_ite_eq']
    split
    · rfl
    · rename_i hn
      rw [mem_range] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega : d-k < m-l), Nat.cast_zero]
  · rw [if_neg h]
    exact sum_eq_zero fun r _ => if_neg (by omega)

theorem mixedSupport {n d m : ℕ} (s A : Finset (Fin n)) (hA : A ⊆ s)
    (hd : s.card ≤ d) (h : pad d s.card A.card m ≠ 0) :
    A.card ≤ m ∧ (s \ A).card ≤ d-m := by
  rw [padClosed] at h
  split at h
  · have he : m-A.card ≤ d-s.card := by
      by_contra! he
      rw [Nat.choose_eq_zero_of_lt he, Nat.cast_zero] at h
      exact h rfl
    rw [card_sdiff_of_subset hA]
    omega
  · exact False.elim (h rfl)
end CyclicBH
namespace CyclicBH
open Polynomial in
lemma spanTransform (d : ℕ) (c : ℕ → ℂ) :
    ∃ a : ℕ → ℂ, ∀ w : ℂ, (∑ j ∈ Finset.range (2*d+1), a j * w ^ j) =
      ∑ m ∈ Finset.range (d+1), c m * ((-((w-1)^2)/4)^m * ((w+1)^2/4)^(d-m)) := by
  let A : ℂ[X] := (X - 1)^2 * C (-1/4)
  let B : ℂ[X] := (X + 1)^2 * C (1/4)
  let P : ℂ[X] := ∑ m ∈ Finset.range (d+1), C (c m) * (A ^ m * B ^ (d-m))
  have hA : A.natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.add_zero]
    exact natDegree_pow_le.trans (by
      have h := natDegree_sub_le (X : ℂ[X]) 1
      rw [natDegree_X, natDegree_one] at h
      omega)
  have hB : B.natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.add_zero]
    exact natDegree_pow_le.trans (by
      have h := natDegree_add_le (X : ℂ[X]) 1
      rw [natDegree_X, natDegree_one] at h
      omega)
  have hP : P.natDegree ≤ 2*d := by
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro m hm
    rw [Finset.mem_range] at hm
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, Nat.zero_add]
    refine natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_pow_le.trans (Nat.mul_le_mul_left m hA))
      (natDegree_pow_le.trans (Nat.mul_le_mul_left (d-m) hB))).trans ?_)
    omega
  refine ⟨P.coeff, fun w => ?_⟩
  have he := congrArg (eval w) (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP))
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] at he
  rw [← he]
  simp only [P, A, B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_sub, eval_one]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (w - 1) ^ 2 * (-1 / 4) = -((w - 1) ^ 2) / 4 by ring,
    show (w + 1) ^ 2 * (1 / 4) = (w + 1) ^ 2 / 4 by ring]
end CyclicBH
namespace CyclicBH
open Finset

lemma antipodal {j k : ℕ} (hj : j ≠ k) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ j / w ^ k = -1 := by
  let r : ℝ := j - (k : ℝ)
  let u : ℂ := (Real.pi : ℂ) * Complex.I / (r : ℂ)
  refine ⟨Complex.exp u, ?_, ?_⟩
  · simp [Complex.norm_exp, u, Complex.div_ofReal_re]
  · rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub,
      ← sub_mul]
    have hr : (r : ℂ) ≠ 0 := by
      simp [r, sub_eq_zero, hj]
    have he : (j : ℂ) - k = (r : ℂ) := by simp [r]
    rw [he, show (r : ℂ) * u = (Real.pi : ℂ) * Complex.I from
      mul_div_cancel₀ _ hr, Complex.exp_pi_mul_I]

lemma diskCoeffFinite (s : Finset ℕ) (a : ℕ → ℂ) (M : ℝ) (k : ℕ)
    (hk : k ∈ s) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ s, a j * z ^ j‖ ≤ M) :
    ‖a k‖ ≤ M := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hsk : ∃ j ∈ s, j ≠ k
    · obtain ⟨j, hj, hne⟩ := hsk
      obtain ⟨w, hw, hr⟩ := antipodal hne
      have hwk : w ^ k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hw]; norm_num))
      let b (i : ℕ) := (a i + a i * (w ^ i / w ^ k)) / 2
      have bk : b k = a k := by simp [b, div_self hwk]
      have bj : b j = 0 := by simp [b, hr]
      rw [← bk]
      refine ih (s.erase j) (erase_ssubset hj) b (mem_erase.mpr ⟨hne.symm,hk⟩) ?_
      intro z hz
      have he := sum_erase_add (f := fun i => b i * z ^ i) s hj
      simp only [bj, zero_mul, add_zero] at he
      rw [he]
      have eq : (∑ i ∈ s, b i * z ^ i) =
          ((∑ i ∈ s, a i * z ^ i) + (∑ i ∈ s, a i * (w*z) ^ i) / w ^ k) / 2 := by
        rw [sum_div, ← sum_add_distrib, sum_div]
        apply sum_congr rfl
        intro i _
        dsimp [b]
        rw [mul_pow]
        ring
      rw [eq, norm_div, Complex.norm_ofNat]
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_pow, hw, one_pow, div_one]
      linarith only [h z hz, h (w*z) (by rw [norm_mul, hw, hz, one_mul])]
    · have hs : s = {k} := by
        ext j
        simp only [mem_singleton]
        exact ⟨fun hj => by_contra fun hn => hsk ⟨j,hj,hn⟩, fun e => e.symm ▸ hk⟩
      simpa [hs] using h 1 (by simp)

lemma diskCoeff (D : ℕ) (a : ℕ → ℂ) (M : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ j ∈ Finset.range (D+1), a j * z ^ j‖ ≤ M)
    (k : ℕ) (hk : k ≤ D) : ‖a k‖ ≤ M :=
  diskCoeffFinite _ a M k (mem_range.mpr (Nat.lt_succ_of_le hk)) h
end CyclicBH

namespace CyclicBH
lemma circleSub (w : ℂ) (hw : ‖w‖ = 1) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    -((w-1)^2)/4 = w * (t : ℂ) ∧ (w+1)^2/4 = w * (1-(t : ℂ)) := by
  have hre := Complex.abs_re_le_norm w
  rw [hw, abs_le] at hre
  have h : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]
  refine ⟨(1-w.re)/2, by linarith, by linarith, ?_, ?_⟩
  · rw [div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)]
    apply Complex.ext <;>
      simp only [pow_two, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im] <;> norm_num <;> linarith only [h]
  · rw [div_eq_iff (by norm_num : (4 : ℂ) ≠ 0)]
    apply Complex.ext <;>
      simp only [pow_two, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.one_im] <;> norm_num <;> linarith only [h]

end CyclicBH

namespace CyclicBH
open Finset

lemma sparse (d : ℕ) (c : ℕ → ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℕ → ℂ, (∀ z : ℂ, (∑ j ∈ Finset.range (2*d+1), b j * z^j) =
      ∑ m ∈ Finset.range (d+1), c m * (-((r : ℂ)*z)^2)^m) ∧
      ∀ m, ‖b (2*m)‖ = ‖c m‖ * r^(2*m) := by
  let b := fun j : ℕ => if j % 2 = 0 then c (j/2) * (- (r : ℂ)^2)^(j/2) else 0
  have he (m : ℕ) : b (2*m) = c m * (- (r : ℂ)^2)^m := by
    simp [b]
  refine ⟨b, ?_, ?_⟩
  · intro z
    let s := (range (d+1)).image (fun j : ℕ => 2*j)
    have hs : s ⊆ range (2*d+1) := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [mem_range] at hj ⊢
      omega
    rw [← sum_subset (f := fun j => b j * z^j) hs (by
      intro i hi hni
      rw [mem_range] at hi
      have h : i % 2 ≠ 0 := by
        intro heven
        exact hni (mem_image.mpr ⟨i/2, mem_range.mpr (by omega), by omega⟩)
      simp [b, h])]
    unfold s
    rw [sum_image (by intro i _ j _ heq; dsimp at heq; omega)]
    apply sum_congr rfl
    intro i _
    rw [he, pow_mul, mul_assoc, ← mul_pow, neg_mul, ← mul_pow]
  · intro m
    rw [he, norm_mul, norm_pow, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, pow_mul]

end CyclicBH
namespace CyclicBH
open Finset
lemma inverseTerm (d m : ℕ) (hm : m ≤ d) (z : ℂ) (hz : 1-z ≠ 0) :
    let w := (1+z)/(1-z)
    (1-z)^(2*d) * ((-((w-1)^2)/4)^m * ((w+1)^2/4)^(d-m)) = (-z^2)^m := by
  intro w
  have h1 : (1-z)^2 * (-((w-1)^2)/4) = -z^2 := by unfold w; field_simp; ring
  have h2 : (1-z)^2 * ((w+1)^2/4) = 1 := by unfold w; field_simp; ring
  rw [pow_mul, show ((1-z)^2)^d = ((1-z)^2)^m * ((1-z)^2)^(d-m) by
        rw [← pow_add, Nat.add_sub_of_le hm], mul_mul_mul_comm, ← mul_pow, ← mul_pow, h1, h2,
        one_pow, mul_one]

lemma unfoldTerm (D j : ℕ) (hj : j ≤ D) (z a : ℂ) (hz : 1-z ≠ 0) :
    (1-z)^D * (a * ((1+z)/(1-z))^j) = a * (1+z)^j * (1-z)^(D-j) := by
  rw [show (1-z)^D = (1-z)^j * (1-z)^(D-j) by rw [← pow_add, Nat.add_sub_of_le hj], div_pow]
  field_simp

lemma transferCircle (d : ℕ) (c : ℕ → ℂ) (M : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖∑ m ∈ range (d+1), bern d m t * c m‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ = 1) :
    ‖∑ m ∈ range (d+1), c m * ((-((w-1)^2)/4)^m * ((w+1)^2/4)^(d-m))‖ ≤ M := by
  obtain ⟨t,ht,hu,h1,h2⟩ := circleSub w hw
  have H := h t ht hu
  refine le_trans (le_of_eq (congrArg norm (show _ = w^d * ∑ m ∈ range (d+1), bern d m t * c m from ?_))) ?_
  · rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [mem_range] at hm
    rw [h1,h2,mul_pow,mul_pow,show w^d = w^m * w^(d-m) by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    unfold bern
    ring
  · rw [norm_mul, norm_pow, hw, one_pow, one_mul]; exact H

lemma smallCircle (d : ℕ) (c : ℕ → ℂ) (M : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖∑ m ∈ range (d+1), bern d m t * c m‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ < 1) :
    ‖∑ m ∈ range (d+1), c m * (-z^2)^m‖ ≤
      ((2*d+1 : ℕ) : ℝ) * (M * (1+‖z‖)^(2*d)) := by
  obtain ⟨a,ha⟩ := spanTransform d c
  have hb := diskCoeff (2*d) a M (fun w hw => by rw [ha]; exact transferCircle d c M h w hw)
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at hz; exact lt_irrefl _ hz)
  have he : (∑ m ∈ range (d+1), c m * (-z^2)^m) =
      ∑ j ∈ range (2*d+1), a j * (1+z)^j * (1-z)^(2*d-j) := by
    have E := congrArg (fun x : ℂ => (1-z)^(2*d)*x) (ha ((1+z)/(1-z)))
    simp only [mul_sum] at E
    refine Eq.trans ?_ (E.symm.trans ?_)
    · apply sum_congr rfl
      intro m hm
      rw [mul_left_comm ((1-z)^(2*d)), inverseTerm d m (Nat.le_of_lt_succ (mem_range.mp hm)) z hn]
    · exact sum_congr rfl fun j hj => unfoldTerm _ _ (Nat.le_of_lt_succ (mem_range.mp hj)) z _ hn
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  rw [← card_range (2*d+1), ← nsmul_eq_mul, ← sum_const]
  rw [card_range]
  apply sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [norm_mul, norm_pow, mul_assoc]
  apply mul_le_mul (hb j hj') _ (by positivity) ((norm_nonneg _).trans (hb j hj'))
  have h1 := norm_add_le (1 : ℂ) z
  have h2 := norm_sub_le (1 : ℂ) z
  rw [norm_one] at h1 h2
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 j)
    (pow_le_pow_left₀ (norm_nonneg _) h2 (2*d-j)) (by positivity) (by positivity)).trans_eq
    (by rw [← pow_add, Nat.add_sub_of_le hj'])

theorem bernsteinRadius (d : ℕ) (c : ℕ → ℂ) (M : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖∑ m ∈ range (d+1), bern d m t * c m‖ ≤ M)
    (m : ℕ) (hm : m ≤ d) (r : ℝ) (hr : 0 < r) (hu : r < 1) :
    ‖c m‖ * r^(2*m) ≤ ((2*d+1 : ℕ) : ℝ) * (M * (1+r)^(2*d)) := by
  obtain ⟨b,hb,he⟩ := sparse d c r hr
  rw [← he]
  apply diskCoeff (2*d) b _ _ _ (by omega)
  intro z hz
  have hnorm : ‖(r : ℂ)*z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one]
  rw [hb]
  simpa only [hnorm] using smallCircle d c M h ((r : ℂ)*z) (by rwa [hnorm])

/-- A subexponential substitute for the sharp Bernstein estimate. -/
theorem bernsteinBound (d : ℕ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖∑ m ∈ range (d+1), bern d m t * c m‖ ≤ M)
    (m : ℕ) (hp : 0 < m) (hm : m ≤ d) :
    ‖c m‖ ≤ ((2*d+1 : ℕ) : ℝ) * (M * Real.exp m) * ((2*d : ℕ) / (m : ℝ))^(2*m) := by
  have hd : 0 < d := hp.trans_le hm
  let r := (m : ℝ) / (↑(2*d : ℕ) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hu : r < 1 := by
    unfold r
    rw [div_lt_one (by positivity)]
    exact_mod_cast (by omega : m < 2*d)
  have he : (1+r)^(2*d) ≤ Real.exp m := by
    have H := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp r) (2*d)
    rw [← Real.exp_nat_mul, add_comm r, show (↑(2*d : ℕ) : ℝ) * r = m by
      unfold r; field_simp] at H
    exact H
  rw [show ((2*d : ℕ) / (m : ℝ)) = r⁻¹ by unfold r; rw [inv_div], inv_pow,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr _)]
  exact (bernsteinRadius d c M h m hm r hr hu).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hM) (by positivity))

theorem polarBound {X I : Type} [Fintype I] {n : ℕ}
    (d : ℕ) (s : I → Finset (Fin n)) (a : I → ℂ)
    (u : I → Fin n → X → ℂ) (hd : ∀ i, (s i).card ≤ d)
    (hc : ∀ i j, j ∉ s i → ∀ z, u i j z = 1)
    (M : ℝ) (hM : 0 ≤ M) (hf : ∀ z : Fin n → X, ‖∑ i, a i * ∏ j, u i j (z j)‖ ≤ M)
    (x y : Fin n → X) (m : ℕ) (hp : 0 < m) (hm : m ≤ d) :
    ‖polar d s a u x y m‖ ≤
      ((2*d+1 : ℕ) : ℝ) * (M * Real.exp m) * ((2*d : ℕ) / (m : ℝ))^(2*m) :=
  bernsteinBound d _ M hM (polarSegment d s a u hd hc M hf x y) m hp hm
end CyclicBH

namespace CyclicBH
open Finset
variable {K I X : Type} [Zero K] [DecidableEq K] {n : ℕ}
def supp (u : Fin n → K) := univ.filter fun j => u j ≠ 0
def cut (u : Fin n → K) (A : Finset (Fin n)) : Fin n → K := fun j => if j ∈ A then u j else 0
lemma supp_cut (u : Fin n → K) (A : Finset (Fin n)) (h : A ⊆ supp u) :
    supp (cut u A) = A := by
  ext j
  by_cases hj : j ∈ A
  · have hn := (mem_filter.mp (h hj)).2
    simp [supp, cut, hj, hn]
  · simp [supp, cut, hj]

lemma split_unique (u v : Fin n → K) (A B : Finset (Fin n))
    (ha : A ⊆ supp u) (hb : B ⊆ supp v)
    (hl : cut u A = cut v B)
    (hr : cut u (supp u \ A) = cut v (supp v \ B)) : u = v ∧ A = B := by
  have he : A = B := by rw [← supp_cut u A ha, hl, supp_cut v B hb]
  subst B
  refine ⟨?_, rfl⟩
  funext j
  by_cases hj : j ∈ A
  · simpa [cut, hj] using congrFun hl j
  · have H := congrFun hr j
    by_cases hu : u j = 0 <;> by_cases hv : v j = 0 <;>
      simp [cut, supp, hj, hu, hv] at H ⊢ <;> exact H

variable [Fintype I]
noncomputable def splitMatrix (d m : ℕ) (u : I → Fin n → K) (a : I → ℂ)
    (p q : Fin n → K) : ℂ :=
  ∑ i, ∑ A ∈ (supp (u i)).powerset,
    if cut (u i) A = p ∧ cut (u i) (supp (u i) \ A) = q then
      a i * pad d (supp (u i)).card A.card m else 0

theorem splitEntry (d m : ℕ) (u : I → Fin n → K) (hu : Function.Injective u)
    (a : I → ℂ) (i : I) (A : Finset (Fin n)) (ha : A ⊆ supp (u i)) :
    splitMatrix d m u a (cut (u i) A) (cut (u i) (supp (u i) \ A)) =
      a i * pad d (supp (u i)).card A.card m := by
  unfold splitMatrix
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [sum_eq_single_of_mem A (mem_powerset.mpr ha), if_pos ⟨rfl,rfl⟩]
    intro B hb hne
    exact if_neg fun H => hne (split_unique _ _ _ _ (mem_powerset.mp hb) ha H.1 H.2).2
  · intro j _ hne
    apply sum_eq_zero
    intro B hb
    exact if_neg fun H => hne (hu (split_unique _ _ _ _ (mem_powerset.mp hb) ha H.1 H.2).1)

theorem splitDominates (d m : ℕ) (u : I → Fin n → K) (hu : Function.Injective u)
    (a : I → ℂ) (i : I) (A : Finset (Fin n)) (ha : A ⊆ supp (u i))
    (h1 : A.card ≤ m) (h2 : (supp (u i) \ A).card ≤ d-m) (hm : m ≤ d) :
    ‖a i‖ ≤ ‖splitMatrix d m u a (cut (u i) A) (cut (u i) (supp (u i) \ A))‖ := by
  rw [splitEntry d m u hu a i A ha, norm_mul, padClosed, if_pos h1, Complex.norm_natCast]
  rw [card_sdiff_of_subset ha] at h2
  apply le_mul_of_one_le_right (norm_nonneg _)
  exact_mod_cast Nat.choose_pos (by omega : m-A.card ≤ d-(supp (u i)).card)

lemma splitDegree (d m : ℕ) (u : I → Fin n → K) (a : I → ℂ)
    (hd : ∀ i, (supp (u i)).card ≤ d) (p q : Fin n → K)
    (h : splitMatrix d m u a p q ≠ 0) :
    (supp p).card ≤ m ∧ (supp q).card ≤ d-m := by
  by_contra hn
  apply h
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro A ha
  have hs := mem_powerset.mp ha
  split
  · next H =>
      obtain ⟨rfl,rfl⟩ := H
      rw [supp_cut _ _ hs, supp_cut _ _ sdiff_subset] at hn
      by_cases hp : pad d (supp (u i)).card A.card m = 0
      · rw [hp,mul_zero]
      exact False.elim (hn (mixedSupport _ _ hs (hd i) hp))
  · rfl

omit [DecidableEq K] in
lemma cut_eval (χ : K → X → ℂ) (hz : χ 0 = 1) (u : Fin n → K)
    (A : Finset (Fin n)) (x : Fin n → X) :
    (∏ j, χ (cut u A j) (x j)) = ∏ j ∈ A, χ (u j) (x j) := by
  simp only [cut, apply_ite χ, ite_apply, hz, Pi.one_apply]
  rw [prod_ite_mem, univ_inter]
variable [Fintype K]
lemma matSum (d m : ℕ) (u : I → Fin n → K) (a : I → ℂ)
    (f g : (Fin n → K) → ℂ) :
    (∑ p, (∑ q, splitMatrix d m u a p q * g q) * f p) =
    ∑ i, ∑ A ∈ (supp (u i)).powerset, a i * pad d (supp (u i)).card A.card m *
       g (cut (u i) (supp (u i) \ A)) * f (cut (u i) A) := by
  simp only [splitMatrix, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Fin n → K))) (t := (univ : Finset I))]
  apply sum_congr rfl
  intro i _
  simp_rw [sum_comm (s := (univ : Finset (Fin n → K))) (t := (supp (u i)).powerset)]
  apply sum_congr rfl
  intro A _
  rw [sum_eq_single_of_mem (cut (u i) A) (mem_univ _)]
  · rw [sum_eq_single_of_mem (cut (u i) (supp (u i) \ A)) (mem_univ _), if_pos ⟨rfl,rfl⟩]
    intro q _ hq
    rw [if_neg (fun h => hq h.2.symm), zero_mul, zero_mul]
  · intro p _ hp
    apply sum_eq_zero
    intro q _
    rw [if_neg (fun h => hp h.1.symm), zero_mul, zero_mul]

lemma splitPolar (d m : ℕ) (u : I → Fin n → K) (a : I → ℂ)
    (χ : K → X → ℂ) (hz : χ 0 = 1) (x y : Fin n → X) :
    (∑ p, (∑ q, splitMatrix d m u a p q * ∏ j, χ (q j) (y j)) * ∏ j, χ (p j) (x j)) =
    polar d (fun i => supp (u i)) a (fun i j => χ (u i j)) x y m := by
  rw [matSum d m u a (fun p => ∏ j, χ (p j) (x j)) (fun q => ∏ j, χ (q j) (y j))]
  simp only [polar, mixedCoeff, mul_sum, cut_eval χ hz]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro A _
  ring
end CyclicBH


namespace CyclicBH
open Finset

lemma baseReal {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (a : ℝ) (f : I → X → ℝ) (M : ℝ) (hzero : ∀ i, ∑ x, f i x = 0)
    (h : ∀ z : I → X, |a + ∑ i, f i (z i)| ≤ M) :
    ∑ i, ∑ x, |f i x| ≤ (Fintype.card X : ℝ) * (2*M) := by
  have maxEx (i : I) : ∃ y, ∀ x, f i x ≤ f i y := by
    obtain ⟨y, _, hy⟩ := exists_max_image univ (f i) univ_nonempty
    exact ⟨y, fun x => hy x (mem_univ _)⟩
  have minEx (i : I) : ∃ y, ∀ x, f i y ≤ f i x := by
    obtain ⟨y, _, hy⟩ := exists_min_image univ (f i) univ_nonempty
    exact ⟨y, fun x => hy x (mem_univ _)⟩
  choose u hu using maxEx
  choose v hv using minEx
  have hq : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu0 (i : I) : 0 ≤ f i (u i) := by
    have hh := sum_le_sum (s := univ) (fun x _ => hu i x)
    rw [hzero, sum_const, card_univ, nsmul_eq_mul] at hh
    exact nonneg_of_mul_nonneg_right hh hq
  have hv0 (i : I) : f i (v i) ≤ 0 := by
    have hh := sum_le_sum (s := univ) (fun x _ => hv i x)
    rw [hzero, sum_const, card_univ, nsmul_eq_mul] at hh
    exact nonpos_of_mul_nonpos_right hh hq
  calc
    _ ≤ ∑ i, ∑ _x : X, (f i (u i) - f i (v i)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro x _
      rw [abs_le]
      constructor <;> linarith only [hu i x, hv i x, hu0 i, hv0 i]
    _ = (Fintype.card X : ℝ) * ((∑ i, f i (u i)) - ∑ i, f i (v i)) := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hq.le
      linarith only [(abs_le.mp (h u)).2, (abs_le.mp (h v)).1]

theorem baseComplex {I X : Type} [Fintype I] [Fintype X] [Nonempty X]
    (a : ℂ) (f : I → X → ℂ) (M : ℝ) (hzero : ∀ i, ∑ x, f i x = 0)
    (h : ∀ z : I → X, ‖a + ∑ i, f i (z i)‖ ≤ M) :
    ‖a‖ ≤ M ∧ ∑ i, ∑ x, ‖f i x‖ ≤ 4 * (Fintype.card X : ℝ) * M := by
  constructor
  · have hq : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hd := (norm_sum_le univ (fun x => a + ∑ i, f i x)).trans
      (sum_le_sum (s := univ) (fun x _ => h (fun _ => x)))
    rw [sum_add_distrib, sum_comm, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul] at hd
    simp only [hzero, sum_const_zero, add_zero, norm_mul, Complex.norm_natCast] at hd
    exact (mul_le_mul_iff_right₀ hq).mp hd
  · have hr := baseReal a.re (fun i x => (f i x).re) M
      (fun i => by rw [← Complex.re_sum, hzero, Complex.zero_re])
      (fun z => by
        rw [← Complex.re_sum, ← Complex.add_re]
        exact (Complex.abs_re_le_norm _).trans (h z))
    have hi := baseReal a.im (fun i x => (f i x).im) M
      (fun i => by rw [← Complex.im_sum, hzero, Complex.zero_im])
      (fun z => by
        rw [← Complex.im_sum, ← Complex.add_im]
        exact (Complex.abs_im_le_norm _).trans (h z))
    refine (sum_le_sum (s := univ) (fun i _ =>
      sum_le_sum (s := univ) (fun x _ => Complex.norm_le_abs_re_add_abs_im (f i x)))).trans ?_
    simp only [sum_add_distrib]
    linarith only [hr, hi]

end CyclicBH

namespace CyclicBH
open Finset
open scoped ComplexConjugate

variable {K G : Type} [Zero K] [DecidableEq K] [Fintype K] [AddGroup G] [Fintype G] {n : ℕ}

lemma layerOneSum {A : Type} [AddCommMonoid A] (F : (Fin n → K) → A)
    (hs : ∀ p, F p ≠ 0 → (univ.filter fun j => p j ≠ 0).card ≤ 1) :
    ∑ p, F p = F 0 + ∑ i : Fin n, ∑ k : K, if k = 0 then 0 else F (Pi.single i k) := by
  classical
  have hd (p : Fin n → K) : F p = (if p = 0 then F p else 0) +
      ∑ i, if p i = 0 then 0 else F p := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases h : F p = 0
    · simp [h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
    change p i ≠ 0 at hi
    rw [if_neg hp, zero_add, sum_eq_single_of_mem i (mem_univ _), if_neg hi]
    intro j _ hji
    have hj : p j = 0 := by
      by_contra hj'
      exact hji (card_le_one_iff.mp (hs p h) (by simp [hj']) (by simp [hi]))
    rw [if_pos hj]
  have hrow (i : Fin n) : (∑ p, if p i = 0 then 0 else F p) =
      ∑ k : K, if k = 0 then 0 else F (Pi.single i k) := by
    rw [← sum_fiberwise univ (fun p : Fin n → K => p i)]
    apply sum_congr rfl
    intro k _
    rw [sum_eq_single_of_mem (Pi.single i k : Fin n → K) (by simp), Pi.single_eq_same]
    intro p hp hne
    obtain ⟨_, hpi⟩ := mem_filter.mp hp
    by_cases h : F p = 0
    · simp [h]
    split
    · rfl
    next hi =>
      exfalso
      apply hne
      funext j
      by_cases hji : j = i
      · subst j; simpa using hpi
      rw [Pi.single_eq_of_ne hji]
      by_contra hj
      exact hji (card_le_one_iff.mp (hs p h) (by simp [hj]) (by simp [hi]))
  rw [sum_congr (s₁ := univ) rfl (fun p _ => hd p), sum_add_distrib, sum_ite_eq',
    if_pos (mem_univ _), sum_comm]
  exact congrArg (F 0 + ·) (sum_congr rfl (fun i _ => hrow i))

omit [Zero K] [DecidableEq K] in
lemma fourierRow (χ : K → G → ℂ) (hi : Function.Injective χ)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y)
    (hn : ∀ k x, ‖χ k x‖ = 1) (b : K → ℂ) :
    ∑ k, ‖b k‖ ≤ (Fintype.card K : ℝ) * ∑ x, ‖∑ k, b k * χ k x‖ := by
  have h (k : K) : ∑ x, (∑ l, b l * χ l x) * conj (χ k x) =
      (Fintype.card G : ℂ) * b k := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm, sum_eq_single_of_mem k (mem_univ _)]
    · simp [Complex.mul_conj', hn, nsmul_eq_mul]
    intro l _ hl
    rw [← mul_sum, characterZero (fun x => χ l x * conj (χ k x)) _ _, mul_zero]
    · intro x y
      simp only [ha, map_mul]
      ring
    · intro h1
      apply hl
      apply hi
      funext x
      have hx := congrFun h1 x
      change χ l x * conj (χ k x) = 1 at hx
      have hk : χ k x * conj (χ k x) = 1 := by simp [Complex.mul_conj', hn]
      exact mul_right_cancel₀ (by intro h0; rw [h0, mul_zero] at hk; exact zero_ne_one hk)
        (hx.trans hk.symm)
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  apply sum_le_sum
  intro k _
  calc
    ‖b k‖ ≤ (Fintype.card G : ℝ) * ‖b k‖ := le_mul_of_one_le_left (norm_nonneg _) hq
    _ = ‖∑ x, (∑ l, b l * χ l x) * conj (χ k x)‖ := by
      rw [h, norm_mul, Complex.norm_natCast]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj, hn, mul_one, le_refl]

theorem baseFourier (χ : K → G → ℂ) (hi : Function.Injective χ) (h0 : χ 0 = 1)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y) (hn : ∀ k x, ‖χ k x‖ = 1)
    (a : (Fin n → K) → ℂ)
    (hs : ∀ p, a p ≠ 0 → (univ.filter fun j => p j ≠ 0).card ≤ 1)
    (M : ℝ) (h : ∀ z : Fin n → G, ‖∑ p, a p * ∏ j, χ (p j) (z j)‖ ≤ M) :
    ∑ p, ‖a p‖ ≤ (1 + 4 * (Fintype.card K : ℝ) * (Fintype.card G : ℝ)) * M := by
  let b := fun (i : Fin n) (k : K) => if k = 0 then 0 else a (Pi.single i k)
  let f := fun (i : Fin n) (x : G) => ∑ k, b i k * χ k x
  have hz (i : Fin n) : ∑ x, f i x = 0 := by
    unfold f
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    by_cases hk : k = 0
    · simp [b, hk]
    rw [← mul_sum, characterZero _ (ha k) (by rw [← h0]; exact hi.ne hk), mul_zero]
  have hb (z : Fin n → G) : ‖a 0 + ∑ i, f i (z i)‖ ≤ M := by
    have he : (∑ p, a p * ∏ j, χ (p j) (z j)) = a 0 + ∑ i, f i (z i) := by
      rw [layerOneSum _ (fun p hp => hs p (left_ne_zero_of_mul hp))]
      simp only [Pi.zero_apply, h0, Pi.one_apply, prod_const_one, mul_one]
      congr 1
      apply sum_congr rfl
      intro i _
      unfold f
      apply sum_congr rfl
      intro k _
      rw [prod_eq_single_of_mem i (mem_univ _), Pi.single_eq_same]
      · simp [b, ite_mul]
      · intro j _ hji
        rw [Pi.single_eq_of_ne hji, h0, Pi.one_apply]
    rw [← he]
    exact h z
  obtain ⟨hc, hf⟩ := baseComplex (a 0) f M hz hb
  have he : ∑ p, ‖a p‖ = ‖a 0‖ + ∑ i, ∑ k, ‖b i k‖ := by
    rw [layerOneSum _ (fun p hp => hs p (by intro hp'; simp [hp'] at hp))]
    simp [b, apply_ite norm]
  rw [he]
  calc
    _ ≤ M + ∑ i, (Fintype.card K : ℝ) * ∑ x, ‖f i x‖ :=
      add_le_add hc (sum_le_sum (fun i _ => fourierRow χ hi ha hn (b i)))
    _ ≤ M + (Fintype.card K : ℝ) * (4 * (Fintype.card G : ℝ) * M) := by
      rw [← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))
    _ = _ := by ring

end CyclicBH


namespace CyclicBH
open Finset

theorem bridge {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] [Nonempty Y]
    (m : ℕ) (hm : 0 < m) (K M : ℝ) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (C : A → B → ℂ) (g : A → Y → ℂ)
    (he : ∀ i, (Fintype.card Y : ℝ) * (∑ j, ‖C i j‖ ^ 2) = ∑ y, ‖g i y‖ ^ 2)
    (hi : ∀ i, (Fintype.card Y : ℝ) * (∑ y, ‖g i y‖ ^ 2) ^ m ≤
      K ^ 4 * (∑ y, ‖g i y‖ ^ (2 * (m : ℝ) / (m + 1))) ^ (m + 1))
    (hp : ∀ y, ∑ i, ‖g i y‖ ^ (2 * (m : ℝ) / (m + 1)) ≤
      M ^ (2 * (m : ℝ) / (m + 1))) :
    ∑ i, (∑ j, ‖C i j‖ ^ 2) ^ ((m : ℝ) / (m + 1)) ≤
      (K ^ (2 / (m : ℝ)) * M) ^ (2 * (m : ℝ) / (m + 1)) := by
  let p := 2 * (m : ℝ) / (m + 1)
  let R := (K ^ (2 / (m : ℝ))) ^ p
  have hr : 0 ≤ R := Real.rpow_nonneg (Real.rpow_nonneg hK _) _
  have hrpow : R ^ (m + 1) = K ^ 4 := by
    dsimp [R, p]
    rw [← Real.rpow_mul hK, ← Real.rpow_mul_natCast hK, Nat.cast_add_one,
      show 2 / (m : ℝ) * (2 * m / (m + 1)) * (m + 1) = ((4 : ℕ) : ℝ) by
        push_cast; field_simp; ring, Real.rpow_natCast]
  have hn : 0 < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos
  have row (i : A) : (Fintype.card Y : ℝ) * (∑ j, ‖C i j‖ ^ 2) ^ ((m : ℝ) / (m + 1)) ≤
      R * ∑ y, ‖g i y‖ ^ p := by
    have hc : 0 ≤ ∑ j, ‖C i j‖ ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m)
      (mul_nonneg hr (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _))
    rw [mul_pow, mul_pow, hrpow, ← Real.rpow_mul_natCast hc, Nat.cast_add_one,
      div_mul_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_natCast]
    have h := hi i
    rw [← he i, mul_pow] at h
    rw [pow_succ', mul_assoc]
    exact h
  rw [Real.mul_rpow (Real.rpow_nonneg hK _) hM]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => row i)).trans ?_
  rw [← mul_sum, sum_comm, mul_left_comm (Fintype.card Y : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hr
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun y _ => hp y))

end CyclicBH

namespace CyclicBH
open Finset
open scoped ComplexConjugate

variable {K G : Type} [Fintype K] [AddGroup G] [Fintype G] {n : ℕ}

lemma modeEnergy (χ : K → G → ℂ) (hu : Function.Injective χ)
    (ha : ∀ a x y, χ a (x+y) = χ a x * χ a y) (hn : ∀ a x, ‖χ a x‖ = 1)
    (C : (Fin n → K) → ℂ) :
    (Fintype.card (Fin n → G) : ℝ) * (∑ q, ‖C q‖ ^ 2) =
      ∑ y : Fin n → G, ‖∑ q, C q * ∏ j, χ (q j) (y j)‖ ^ 2 := by
  classical
  let f := fun (q : Fin n → K) (y : Fin n → G) => ∏ j, χ (q j) (y j)
  have ho : ∀ q r, q ≠ r → ∑ y, f q y * conj (f r y) = 0 := by
    intro q r h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply prodOrth (fun i => χ (q i)) (fun i => χ (r i))
    refine ⟨j, characterZero (fun x => χ (q j) x * conj (χ (r j) x)) ?_ ?_⟩
    · intro x y
      simp only [ha, map_mul]
      ring
    · intro he
      apply hu.ne hj
      funext x
      have hx := congrFun he x
      change χ (q j) x * conj (χ (r j) x) = 1 at hx
      have h1 : χ (r j) x * conj (χ (r j) x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      calc
        _ = χ (q j) x * (χ (r j) x * conj (χ (r j) x)) := by rw [h1, mul_one]
        _ = χ (r j) x * (χ (q j) x * conj (χ (r j) x)) := by ring
        _ = _ := by rw [hx, mul_one]
  change _ = ∑ y, ‖∑ q, C q * f q y‖ ^ 2
  rw [energy f ho C, mul_comm, sum_mul]
  apply sum_congr rfl
  intro q _
  simp [f, norm_prod, hn]

lemma modeMoment [Zero K] [DecidableEq K] (χ : K → G → ℂ) (hu : Function.Injective χ)
    (hz : χ 0 = 1) (ha : ∀ a x y, χ a (x+y) = χ a x * χ a y)
    (hn : ∀ a x, ‖χ a x‖ = 1) (C : (Fin n → K) → ℂ) (k m : ℕ) (hm : 0 < m)
    (hd : ∀ q, C q ≠ 0 → (univ.filter fun j => q j ≠ 0).card ≤ k) :
    (Fintype.card (Fin n → G) : ℝ) *
      (∑ y : Fin n → G, ‖∑ q, C q * ∏ j, χ (q j) (y j)‖ ^ 2) ^ m ≤
    (((Fintype.card G : ℝ) + 2) ^ k) ^ 4 *
      (∑ y : Fin n → G, ‖∑ q, C q * ∏ j, χ (q j) (y j)‖ ^
        (2 * (m : ℝ) / (m + 1))) ^ (m + 1) := by
  classical
  let u := fun (q : {q // C q ≠ 0}) (j : Fin n) => χ (q.val j)
  have hU : Function.Injective u := by
    intro q r h
    exact Subtype.ext (funext fun j => hu (congrFun h j))
  have hD : ∀ q, Set.ncard {j | u q j ≠ 1} ≤ k := by
    intro q
    have hset : {j | u q j ≠ 1} = (univ.filter fun j => q.val j ≠ 0 : Finset (Fin n)) := by
      ext j
      simp only [Set.mem_setOf_eq, u, mem_coe, mem_filter, mem_univ, true_and]
      rw [← hz, ne_eq, ne_eq, hu.eq_iff]
    rw [hset, Set.ncard_coe_finset]
    exact hd _ q.property
  have he (y : Fin n → G) : (∑ q, C q * ∏ j, χ (q j) (y j)) =
      ∑ q : {q // C q ≠ 0}, C q.val * ∏ j, u q j (y j) := by
    let F := fun q => C q * ∏ j, χ (q j) (y j)
    have heq := Fintype.sum_subtype_add_sum_subtype (fun q => C q ≠ 0) F
    have hz' : (∑ q : {q // ¬ C q ≠ 0}, F q.val) = 0 := by
      apply sum_eq_zero
      intro q _
      simp [F, not_not.mp q.property]
    rw [hz', add_zero] at heq
    exact heq.symm
  simp_rw [he]
  exact characterBound k m hm u hU (fun _ _ => ha _) (fun _ _ => hn _) hD
    (fun q => C q.val)

end CyclicBH

namespace CyclicBH
open Finset

def eraseBlock {I X : Type} (i : I) (y : I → X) : ({j : I // j ≠ i} → X) :=
  fun j => y j

lemma eraseBlock_injective {I X : Type} (i : I) {y z : I → X} (h : y i = z i)
    (he : eraseBlock i y = eraseBlock i z) : y = z := by
  funext j
  by_cases hj : j = i
  · simpa [hj] using h
  exact congrFun he ⟨j, hj⟩

lemma sortedRow {I X B : Type} [Fintype I] [Fintype X] [Fintype B]
    [DecidableEq I] [DecidableEq X] (i : I) (b : (I → X) → ℝ)
    (hb : ∀ y, 0 ≤ b y) (C : X → B → ℂ) (key : (I → X) → B)
    (hinj : ∀ x, Set.InjOn key {y | y i = x ∧ b y ≠ 0})
    (hC : ∀ y, b y ≤ ‖C (y i) (key y)‖) (x : X) :
    row (fun y => y i) b x ≤ ∑ j, ‖C x j‖ ^ 2 := by
  classical
  let s := univ.filter (fun y : I → X => y i = x ∧ b y ≠ 0)
  have hs (y : I → X) : y ∈ s ↔ y i = x ∧ b y ≠ 0 := by simp [s]
  have hk : Set.InjOn key ↑s := (hinj x).mono (fun y hy => (hs y).mp hy)
  calc
    _ = ∑ y ∈ s, b y ^ 2 := by
      unfold row
      rw [← sum_filter]
      symm
      apply sum_subset
      · intro y hy
        exact mem_filter.mpr ⟨mem_univ _, ((hs y).mp hy).1⟩
      · intro y hy hny
        have hz : b y = 0 := by
          by_contra h
          exact hny ((hs y).mpr ⟨(mem_filter.mp hy).2, h⟩)
        simp [hz]
    _ ≤ ∑ j ∈ s.image key, ‖C x j‖ ^ 2 := by
      rw [sum_image hk]
      apply sum_le_sum
      intro y hy
      rw [← ((hs y).mp hy).1]
      exact pow_le_pow_left₀ (hb y) (hC y) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sq_nonneg _)

lemma compressedSum {I X A : Type} [Fintype I] [Fintype X] [Fintype A]
    [DecidableEq I] [DecidableEq X] (b : (I → X) → ℝ) (encode : A → I → X)
    (hinj : Function.Injective encode) (coeff : A → ℂ)
    (hout : ∀ y, y ∉ Set.range encode → b y = 0)
    (henc : ∀ a, b (encode a) = ‖coeff a‖) (p : ℝ) (hp : 0 < p) :
    ∑ y, b y ^ p = ∑ a, ‖coeff a‖ ^ p := by
  classical
  calc
    _ = ∑ y ∈ univ.image encode, b y ^ p := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      have hn : y ∉ Set.range encode := by
        rintro ⟨a, rfl⟩
        exact hy (mem_image_of_mem _ (mem_univ a))
      rw [hout y hn, Real.zero_rpow hp.ne']
    _ = _ := by rw [sum_image hinj.injOn]; simp_rw [henc]

end CyclicBH

namespace CyclicBH
open Finset

lemma supportPartition {I : Type} [Fintype I] [DecidableEq I] {n d : ℕ}
    (s : Finset (Fin n)) (hs : s.card ≤ d) (v : I → ℕ) (hv : ∑ i, v i = d) :
    ∃ A : I → Finset (Fin n), (∀ i, A i ⊆ s) ∧ (∀ i, (A i).card ≤ v i) ∧
      (∀ i, (s \ A i).card ≤ d - v i) ∧ (∀ j ∈ s, ∃ i, j ∈ A i) := by
  classical
  have hcard : Fintype.card ↥s ≤ Fintype.card (Σ i, Fin (v i)) := by
    simpa [Fintype.card_sigma, hv] using hs
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let A (i : I) := s.filter (fun j => ∃ h : j ∈ s, (e ⟨j,h⟩).1 = i)
  have hsub (i : I) : A i ⊆ s := filter_subset _ _
  have hcover (j : Fin n) (hj : j ∈ s) : ∃ i, j ∈ A i :=
    ⟨(e ⟨j,hj⟩).1, mem_filter.mpr ⟨hj, hj, rfl⟩⟩
  have hsize (i : I) : (A i).card ≤ v i := by
    let g : ↥(A i) → Σ i, Fin (v i) := fun j => e ⟨j.val, hsub i j.property⟩
    have hg (j : ↥(A i)) : (g j).1 = i := by
      obtain ⟨_, h⟩ := (mem_filter.mp j.property).2
      exact h
    let f : ↥(A i) → Fin (v i) := fun j => Fin.cast (congrArg v (hg j)) (g j).2
    have hf (j : ↥(A i)) : (⟨i, f j⟩ : Σ k, Fin (v k)) = g j := by
      suffices ∀ (p : Σ k, Fin (v k)) (h : p.1 = i),
          (⟨i, Fin.cast (congrArg v h) p.2⟩ : Σ k, Fin (v k)) = p from this _ (hg j)
      rintro ⟨k, a⟩ h
      change k = i at h
      subst k
      rfl
    have hinj : Function.Injective f := by
      intro j k hjk
      have h : g j = g k := by rw [← hf j, ← hf k, hjk]
      exact Subtype.ext (congrArg (fun a : ↥s => a.val) (e.injective h))
    simpa using Fintype.card_le_of_injective f hinj
  refine ⟨A, hsub, hsize, ?_, hcover⟩
  intro i
  have hrest : s \ A i ⊆ (univ.erase i).biUnion A := by
    intro j hj
    obtain ⟨hjs, hji⟩ := mem_sdiff.mp hj
    obtain ⟨k, hk⟩ := hcover j hjs
    exact mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨fun he => hji (he ▸ hk), mem_univ k⟩, hk⟩
  refine (card_le_card hrest).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (s := univ.erase i) (fun k _ => hsize k)).trans ?_
  have h := sum_erase_add univ v (mem_univ i)
  rw [hv] at h
  omega

end CyclicBH

namespace CyclicBH
open Finset

theorem packBound {K I J : Type} [Fintype K] [Zero K] [DecidableEq K] [Fintype I]
    [Fintype J] [DecidableEq J] [Nonempty J] {n d : ℕ} (v : J → ℕ) (hv : ∑ j, v j = d)
    (hp : ∀ j, 0 < v j) (u : I → Fin n → K) (hu : Function.Injective u)
    (hd : ∀ i, (supp (u i)).card ≤ d) (a : I → ℂ) (M : ℝ) (hM : 0 < M)
    (h : ∀ j, ∑ p, (∑ q, ‖splitMatrix d (v j) u a p q‖ ^ 2) ^ ((v j : ℝ)/(v j+1)) ≤
      M ^ (2*(v j : ℝ)/(v j+1))) :
    ∑ i, ‖a i‖ ^ (2*(d : ℝ)/(d+1)) ≤ M ^ (2*(d : ℝ)/(d+1)) := by
  classical
  choose A hA hs ht hc using fun i => supportPartition (supp (u i)) (hd i) v hv
  let encode (i : I) (j : J) := cut (u i) (A i j)
  have reco (i k : I) (he : encode i = encode k) (l : Fin n) (hl : u i l ≠ 0) :
      u i l = u k l := by
    obtain ⟨j, hj⟩ := hc i l (mem_filter.mpr ⟨mem_univ _, hl⟩)
    have he' : cut (u i) (A i j) = cut (u k) (A k j) := congrFun he j
    have eq : A i j = A k j := by
      rw [← supp_cut _ _ (hA i j), he', supp_cut _ _ (hA k j)]
    simpa [cut, hj, show l ∈ A k j from eq ▸ hj] using congrFun he' l
  have hinj : Function.Injective encode := by
    intro i k he
    apply hu
    funext l
    by_cases hi : u i l = 0
    · by_cases hk : u k l = 0
      · exact hi.trans hk.symm
      exact (reco k i he.symm l hk).symm
    exact reco i k he l hi
  let b := Function.extend encode (fun i => ‖a i‖) (fun _ => (0 : ℝ))
  have hout (y) (hy : y ∉ Set.range encode) : b y = 0 :=
    Function.extend_apply' _ _ _ hy
  have henc (i) : b (encode i) = ‖a i‖ := hinj.extend_apply _ _ i
  have hb (y) : 0 ≤ b y := by
    by_cases hy : y ∈ Set.range encode
    · obtain ⟨i, rfl⟩ := hy
      rw [henc]
      exact norm_nonneg _
    exact (hout y hy).ge
  have hsum : (∑ j, (v j : ℝ)) = d := by exact_mod_cast hv
  have hpos : 0 < d := hv ▸ sum_pos (fun j _ => hp j) univ_nonempty
  rw [← compressedSum b encode hinj a hout henc _ (by positivity), ← hsum]
  refine bleiBlocks (X := fun _ : J => Fin n → K) (fun j => (v j : ℝ))
    (fun j => Nat.cast_pos.mpr (hp j)) b hb M hM ?_
  intro j
  let rest (i : I) := cut (u i) (supp (u i) \ A i j)
  let key := Function.extend encode rest (fun _ => 0)
  have hkey (i : I) : key (encode i) = rest i := hinj.extend_apply _ _ i
  have hk (p) : Set.InjOn key {y | y j = p ∧ b y ≠ 0} := by
    intro y hy z hz he
    obtain ⟨i, rfl⟩ := (show y ∈ Set.range encode from by_contra fun hn => hy.2 (hout y hn))
    obtain ⟨k, rfl⟩ := (show z ∈ Set.range encode from by_contra fun hn => hz.2 (hout z hn))
    rw [hkey, hkey] at he
    exact congrArg encode (hu (split_unique _ _ _ _ (hA i j) (hA k j)
      (hy.1.trans hz.1.symm) he).1)
  have he (y) : b y ≤ ‖splitMatrix d (v j) u a (y j) (key y)‖ := by
    by_cases hy : y ∈ Set.range encode
    · obtain ⟨i, rfl⟩ := hy
      rw [henc, hkey]
      have hj : v j ≤ d := hv ▸ single_le_sum (f := v) (fun k _ => Nat.zero_le _) (mem_univ j)
      exact splitDominates d (v j) u hu a i (A i j) (hA i j) (hs i j) (ht i j) hj
    rw [hout y hy]
    exact norm_nonneg _
  refine le_trans (sum_le_sum ?_) (h j)
  intro p _
  exact Real.rpow_le_rpow (row_nonneg _ _ _)
    (sortedRow j b hb (splitMatrix d (v j) u a) key hk he p) (by positivity)

end CyclicBH

namespace CyclicBH
open Finset

lemma balancedBlocks (d m : ℕ) (hp : 0 < m) (hm : m ≤ d) :
    ∃ v : Fin (d/m) → ℕ, (∑ j, v j = d) ∧ ∀ j, m ≤ v j ∧ v j ≤ 2*m := by
  let i : Fin (d / m) := ⟨0, Nat.div_pos hm hp⟩
  refine ⟨fun j => m + if j = i then d % m else 0, ?_, ?_⟩
  · simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      sum_ite_eq', mem_univ, if_true]
    exact Nat.div_add_mod' d m
  · intro j
    have h := Nat.mod_lt d hp
    dsimp only
    split <;> omega

end CyclicBH

namespace CyclicBH
noncomputable def loss (q d m : ℕ) : ℝ :=
  (((q : ℝ)+2)^(d-m)) ^ (2/(m : ℝ)) *
    (((2*d+1 : ℕ) : ℝ) * Real.exp m * ((2*d : ℕ)/(m : ℝ))^(2*m))

lemma log_loss (q d m : ℕ) (hp : 0 < m) (hm : m ≤ d) :
    Real.log (loss q d m) ≤ 2 * d / (m : ℝ) * Real.log ((q : ℝ)+2) +
      Real.log (2*(d : ℝ)+1) + m + 2*m*Real.log (2*(d : ℝ)+1) := by
  have hd : 0 < d := hp.trans_le hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hq : 0 ≤ Real.log ((q : ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) q)])
  have hratio : Real.log (2 * (d : ℝ) / m) ≤ Real.log (2 * (d : ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    exact (div_le_self (by positivity) hm').trans (by linarith)
  unfold loss
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  push_cast
  have hfirst := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show ((d-m : ℕ) : ℝ) ≤ (d : ℝ) by exact_mod_cast Nat.sub_le d m) hq)
    (show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity)
  have hlast := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * (m : ℝ) by positivity)
  simp only [div_eq_mul_inv] at hfirst hlast ⊢
  linarith only [hfirst, hlast]

lemma log_loss_one (q d : ℕ) (hd : 0 < d) :
    Real.log (loss q d 1) ≤ (2 * Real.log ((q : ℝ)+2) + 7) * d := by
  have h := log_loss q d 1 (by decide) hd
  simp only [Nat.cast_one, div_one, mul_one] at h
  have hl := Real.log_le_sub_one_of_pos (show 0 < 2 * (d : ℝ) + 1 by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith only [h, hl, hd']

end CyclicBH


namespace CyclicBH

lemma optimalBlock (d : ℕ) (hd : 2 ≤ d) :
    let L := Real.log (2 * (d : ℝ) + 1)
    ∃ m : ℕ, 0 < m ∧ m ≤ d ∧
      (d : ℝ) / m ≤ 2 * Real.sqrt (d * L) ∧
      (m : ℝ) * L ≤ 2 * Real.sqrt (d * L) := by
  let L := Real.log (2 * (d : ℝ) + 1)
  let R := Real.sqrt (d * L)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlo : 1/2 ≤ L := by
    have hi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at hi
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith : (2 : ℝ) ≤ 2 * (d : ℝ) + 1))
    linarith
  have hup : L ≤ 2 * d := by
    unfold L
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (d : ℝ) + 1)
  have hL : 0 < L := by linarith
  have hprod : 1 ≤ (d : ℝ) * L := by nlinarith
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr hprod
  have hR2 : R ^ 2 = d * L := Real.sq_sqrt (by linarith)
  let m := ⌈R / L⌉₊
  have hlow : R ≤ (m : ℝ) * L := (div_le_iff₀ hL).mp (Nat.le_ceil _)
  have hm : 0 < (m : ℝ) := pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * L) hL.le
  refine ⟨m, by exact_mod_cast hm, Nat.ceil_le.mpr ((div_le_iff₀ hL).mpr ?_), ?_, ?_⟩
  · nlinarith
  · apply (div_le_iff₀ hm).mpr
    apply le_of_mul_le_mul_right _ hL
    nlinarith only [hR2, sq_nonneg R, mul_le_mul_of_nonneg_left hlow (by linarith : 0 ≤ R)]
  · change (m : ℝ) * L ≤ 2 * R
    by_cases h : R ≤ L
    · have h1 : m ≤ 1 := Nat.ceil_le.mpr (by simpa using (div_le_one hL).mpr h)
      have h1' : (m : ℝ) ≤ 1 := by exact_mod_cast h1
      have he : L / 2 ≤ R := Real.le_sqrt_of_sq_le (by
        nlinarith only [mul_le_mul_of_nonneg_right hup hL.le, sq_nonneg L])
      nlinarith
    · have h' : (m : ℝ) < R / L + 1 := Nat.ceil_lt_add_one (by
        exact div_nonneg (by linarith) hL.le)
      have h'' := mul_lt_mul_of_pos_right h' hL
      rw [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] at h''
      linarith

end CyclicBH


namespace CyclicBH

lemma growth (q d m j : ℕ) (hd : 2 ≤ d) (hp : 0 < m) (hj : m ≤ j)
    (hu : j ≤ 2*m) (hdj : j ≤ d)
    (h1 : (d:ℝ)/m ≤ 2*Real.sqrt (d * Real.log (2*(d:ℝ)+1)))
    (h2 : (m:ℝ)*Real.log (2*(d:ℝ)+1) ≤ 2*Real.sqrt (d * Real.log (2*(d:ℝ)+1))) :
    loss q d j * loss q j 1 ≤ Real.exp ((100 + 30*Real.log ((q:ℝ)+2))*
      Real.sqrt (d * Real.log (2*(d:ℝ)+1))) := by
  have hjp := hp.trans_le hj
  have hdp := hjp.trans_le hdj
  have hld : 0 < loss q d j := by unfold loss; positivity
  have hlj : 0 < loss q j 1 := by unfold loss; positivity
  apply (Real.log_le_iff_le_exp (mul_pos hld hlj)).mp
  rw [Real.log_mul hld.ne' hlj.ne']
  refine (add_le_add (log_loss q d j hjp hdj) (log_loss_one q j hjp)).trans ?_
  let L := Real.log (2*(d:ℝ)+1)
  let R := Real.sqrt (d * L)
  let Q := Real.log ((q:ℝ)+2)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 1/2 ≤ L := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2*d+1 by linarith))
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hQ : 0 ≤ Q := Real.log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) q)])
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hp
  have hju : (j : ℝ) ≤ 2*m := by exact_mod_cast hu
  have hjR : (j : ℝ) ≤ 8*R := by
    change (m:ℝ)*L ≤ 2*R at h2
    linarith only [hju, h2, mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) m)]
  have hLR : L ≤ 2*R := by
    exact (le_mul_of_one_le_left hL0 hm').trans h2
  have hjL : (j:ℝ)*L ≤ 4*R := by
    change (m:ℝ)*L ≤ 2*R at h2
    linarith only [mul_le_mul_of_nonneg_right hju hL0, h2]
  have hr : (d:ℝ)/j ≤ 2*R :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hj)).trans h1
  change 2*d/(j:ℝ)*Q + L + j + 2*j*L + (2*Q + 7)*j ≤ (100 + 30*Q)*R
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right hr hQ, hLR, hjR, hjL,
    mul_le_mul_of_nonneg_right hjR hQ, mul_nonneg hQ hR, hR]

end CyclicBH

namespace CyclicBH
open Finset
variable {G K : Type} [Fintype G] [AddGroup G] [Fintype K] [Zero K] [DecidableEq K]

def BH (χ : K → G → ℂ) (n d : ℕ) (B : ℝ) : Prop :=
  ∀ (a : (Fin n → K) → ℂ), (∀ p, a p ≠ 0 → (supp p).card ≤ d) →
    ∀ M : ℝ, 0 < M → (∀ z : Fin n → G, ‖∑ p, a p * ∏ j, χ (p j) (z j)‖ ≤ M) →
    ∑ p, ‖a p‖ ^ (2*(d : ℝ)/(d+1)) ≤ (B*M) ^ (2*(d : ℝ)/(d+1))

lemma loss_pos (q d m : ℕ) (hp : 0 < m) (hm : m ≤ d) : 0 < loss q d m := by
  have : 0 < d := hp.trans_le hm
  unfold loss
  positivity
variable (χ : K → G → ℂ) (hi : Function.Injective χ) (hz : χ 0 = 1)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y) (hn : ∀ k x, ‖χ k x‖ = 1)
include hi hz ha hn
theorem initial (n : ℕ) : BH χ n 1 (1+4*(Fintype.card K : ℝ)*Fintype.card G) := by
  intro a hs M _ h
  have he : 2*((1 : ℕ) : ℝ)/(((1 : ℕ) : ℝ)+1) = 1 := by norm_num
  simp only [he, Real.rpow_one]
  exact baseFourier χ hi hz ha hn a hs M h

theorem mixedStep {I : Type} [Fintype I] {n d m : ℕ}
    (hp : 0 < m) (hm : m ≤ d) (B : ℝ) (hB : 0 < B) (ih : BH χ n m B)
    (u : I → Fin n → K) (hd : ∀ i, (supp (u i)).card ≤ d)
    (a : I → ℂ) (M : ℝ) (hM : 0 < M)
    (hf : ∀ z : Fin n → G, ‖∑ i, a i * ∏ j, χ (u i j) (z j)‖ ≤ M) :
    ∑ p, (∑ q, ‖splitMatrix d m u a p q‖ ^ 2) ^ ((m : ℝ)/(m+1)) ≤
      (loss (Fintype.card G) d m * B * M) ^ (2*(m : ℝ)/(m+1)) := by
  let C := splitMatrix d m u a
  let g := fun p (y : Fin n → G) => ∑ q, C p q * ∏ j, χ (q j) (y j)
  let P := ((2*d+1 : ℕ) : ℝ) * (M * Real.exp m) * ((2*d : ℕ)/(m : ℝ))^(2*m)
  have hdp : 0 < d := hp.trans_le hm
  have hP : 0 < P := by unfold P; positivity
  have H (y : Fin n → G) : ∑ p, ‖g p y‖ ^ (2*(m : ℝ)/(m+1)) ≤
      (B*P) ^ (2*(m : ℝ)/(m+1)) := by
    refine ih (fun p => g p y) ?_ P hP ?_
    · intro p h
      by_contra hbad
      apply h
      apply sum_eq_zero
      intro q _
      have h0 : C p q = 0 := by
        by_contra hh
        exact hbad (splitDegree d m u a hd p q hh).1
      rw [h0, zero_mul]
    · intro x
      unfold g C
      rw [splitPolar d m u a χ hz x y]
      refine polarBound _ _ _ _ hd ?_ M hM.le hf x y m hp hm
      intro i j hj
      have h0 : u i j = 0 := by simpa [supp] using hj
      simp [h0, hz]
  refine (bridge m hp (((Fintype.card G : ℝ)+2)^(d-m)) (B*P) (by positivity)
    (by positivity) C g (fun p => modeEnergy χ hi ha hn (C p))
    (fun p => modeMoment χ hi hz ha hn (C p) (d-m) m hp
      (fun q h => (splitDegree d m u a hd p q h).2)) H).trans_eq ?_
  congr 1
  unfold loss P
  ring

theorem recurrence {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {n d : ℕ}
    (hd : 0 < d) (v : J → ℕ) (hv : ∑ j, v j = d) (hp : ∀ j, 0 < v j)
    (B : J → ℝ) (hB : ∀ j, 0 < B j) (ih : ∀ j, BH χ n (v j) (B j))
    (D : ℝ) (hD : 0 < D) (hl : ∀ j, loss (Fintype.card G) d (v j) * B j ≤ D) :
    BH χ n d D := by
  classical
  intro a hs M hM hf
  let P := fun p => a p ≠ 0
  let u : Subtype P → Fin n → K := Subtype.val
  have hu : Function.Injective u := Subtype.val_injective
  have hdeg : ∀ i, (supp (u i)).card ≤ d := fun i => hs _ i.property
  have hF (z : Fin n → G) : ‖∑ i, a (u i) * ∏ j, χ (u i j) (z j)‖ ≤ M := by
    have H := hf z
    rw [← Fintype.sum_subtype_add_sum_subtype P, sum_eq_zero (s := (univ : Finset {p // ¬ P p})), add_zero] at H
    · exact H
    · intro i _
      rw [show a i.val = 0 from not_ne_iff.mp i.property, zero_mul]
  rw [← Fintype.sum_subtype_add_sum_subtype P, sum_eq_zero (s := (univ : Finset {p // ¬ P p})), add_zero]
  · refine packBound v hv hp u hu hdeg (fun i => a (u i)) (D*M) (by positivity) ?_
    intro j
    have hj : v j ≤ d := by rw [← hv]; exact single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ j)
    refine (mixedStep χ hi hz ha hn (hp j) hj (B j) (hB j) (ih j) u hdeg _ M hM hF).trans ?_
    exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (loss_pos _ _ _ (hp j) hj).le (hB j).le) hM.le)
      (mul_le_mul_of_nonneg_right (hl j) hM.le) (by positivity)
  · intro i _
    rw [show a i.val = 0 from not_ne_iff.mp i.property, norm_zero, Real.zero_rpow (by positivity)]

theorem coarse (n d : ℕ) (hd : 0 < d) :
    BH χ n d (loss (Fintype.card G) d 1 * (1+4*(Fintype.card K : ℝ)*Fintype.card G)) := by
  have h := loss_pos (Fintype.card G) d 1 (by decide) hd
  haveI : NeZero d := ⟨hd.ne'⟩
  exact recurrence χ hi hz ha hn hd (fun _ : Fin d => 1) (by simp)
    (fun _ => by decide) (fun _ => 1+4*(Fintype.card K : ℝ)*Fintype.card G)
    (fun _ => by positivity) (fun _ => initial χ hi hz ha hn n) _ (by positivity) (fun _ => le_rfl)

noncomputable def bound (q k d : ℕ) : ℝ :=
  Real.exp ((100 + 30*Real.log ((q:ℝ)+2))*Real.sqrt (d * Real.log (2*(d:ℝ)+1))) *
    (1+4*(k : ℝ)*q)

theorem subexponentialBH (n d : ℕ) (hd : 2 ≤ d) :
    BH χ n d (bound (Fintype.card G) (Fintype.card K) d) := by
  obtain ⟨m,hp,hm,h1,h2⟩ := optimalBlock d hd
  obtain ⟨v,hv,hj⟩ := balancedBlocks d m hp hm
  haveI : NeZero (d/m) := ⟨(Nat.div_pos hm hp).ne'⟩
  have hpj (j) := hp.trans_le (hj j).1
  let A := 1+4*(Fintype.card K : ℝ)*Fintype.card G
  have hA : 0 < A := by unfold A; positivity
  have hB (j) := mul_pos (loss_pos (Fintype.card G) (v j) 1 (by decide) (hpj j)) hA
  refine recurrence χ hi hz ha hn (by omega) v hv hpj _ hB
    (fun j => coarse χ hi hz ha hn n (v j) (hpj j)) _ (by unfold bound; positivity) ?_
  intro j
  have hdj : v j ≤ d := by rw [← hv]; exact single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (growth _ d m (v j) hd hp (hj j).1 (hj j).2 hdj h1 h2) hA.le
end CyclicBH


namespace CyclicBH
open Complex

noncomputable def cyc (q : ℕ) [NeZero q] (k x : ZMod q) : ℂ :=
  exp (2 * (Real.pi : ℂ) * I * ((k * x).val : ℂ) / q)

lemma cyc_zero (q : ℕ) [NeZero q] : cyc q 0 = 1 := by
  funext x
  simp [cyc]

lemma cyc_norm (q : ℕ) [NeZero q] : ∀ k x, ‖cyc q k x‖ = 1 := by
  intro k x
  unfold cyc
  convert Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (k * x).val / q) using 3
  push_cast
  ring

lemma cyc_add (q : ℕ) [NeZero q] : ∀ k x y, cyc q k (x+y) = cyc q k x * cyc q k y := by
  intro k x y
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold cyc
  rw [mul_add, ZMod.val_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  let A := (k*x).val + (k*y).val
  refine ⟨-((A / q : ℕ) : ℤ), ?_⟩
  have he : ((A % q : ℕ) : ℂ) + (q : ℂ) * ((A / q : ℕ) : ℂ) =
      ((k*x).val : ℂ) + ((k*y).val : ℂ) := by
    exact_mod_cast Nat.mod_add_div A q
  rw [Int.cast_neg, Int.cast_natCast, show ((A % q : ℕ) : ℂ) =
    ((k*x).val : ℂ) + ((k*y).val : ℂ) - (q : ℂ) * ((A / q : ℕ) : ℂ)
      from eq_sub_of_add_eq he]
  field_simp
  ring

lemma cyc_inj (q : ℕ) [NeZero q] : Function.Injective (cyc q) := by
  intro k l h
  have he := congrFun h 1
  simp only [cyc, mul_one, Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨n, hn⟩ := he
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hp : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hk : (k.val : ℂ) = (l.val : ℂ) + (n : ℂ) * q := by
    apply mul_left_cancel₀ hp
    rw [div_eq_iff hq, add_mul, div_mul_cancel₀ _ hq] at hn
    rw [hn]
    ring
  have hz : (k.val : ℤ) = (l.val : ℤ) + n * (q : ℤ) := by exact_mod_cast hk
  have hs := congrArg (fun z : ℤ => (z : ZMod q)) hz
  simpa [ZMod.natCast_zmod_val, ZMod.natCast_self] using hs

end CyclicBH

namespace CyclicBH
open Finset
open scoped ComplexConjugate
variable {G : Type} [Fintype G] {n : ℕ}

noncomputable def fourier (χ : G → G → ℂ) (f : (Fin n → G) → ℂ) (p : Fin n → G) : ℂ :=
  (∑ z, f z * conj (∏ j, χ (p j) (z j))) / (Fintype.card (Fin n → G) : ℂ)

lemma fourierInversion [AddGroup G] (χ : G → G → ℂ) (hi : Function.Injective χ)
    (ha : ∀ k x y, χ k (x+y) = χ k x * χ k y) (hn : ∀ k x, ‖χ k x‖ = 1)
    (hs : ∀ a b, χ a b = χ b a) (f : (Fin n → G) → ℂ) (x : Fin n → G) :
    (∑ p, fourier χ f p * ∏ j, χ (p j) (x j)) = f x := by
  classical
  let N := (Fintype.card (Fin n → G) : ℂ)
  have hN : N ≠ 0 := by unfold N; exact_mod_cast (Fintype.card_pos (α := Fin n → G)).ne'
  let F (z p : Fin n → G) := ∏ j, χ (p j) (z j)
  have ho (z : Fin n → G) (hz : z ≠ x) : ∑ p, F x p * conj (F z p) = 0 := by
    have sym (y p : Fin n → G) : F y p = ∏ j, χ (y j) (p j) :=
      prod_congr rfl (fun j _ => hs _ _)
    simp_rw [sym]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (Ne.symm hz)
    apply prodOrth (fun i => χ (x i)) (fun i => χ (z i))
    refine ⟨j, characterZero (fun t => χ (x j) t * conj (χ (z j) t)) ?_ ?_⟩
    · intro s t
      simp only [ha, map_mul]
      ring
    · intro he
      apply hi.ne hj
      funext t
      have ht := congrFun he t
      change χ (x j) t * conj (χ (z j) t) = 1 at ht
      have h1 : χ (z j) t * conj (χ (z j) t) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
      calc
        _ = χ (x j) t * (χ (z j) t * conj (χ (z j) t)) := by rw [h1, mul_one]
        _ = χ (z j) t * (χ (x j) t * conj (χ (z j) t)) := by ring
        _ = _ := by rw [ht, mul_one]
  have he (p : Fin n → G) : F x p * conj (F x p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [F, norm_prod, hn]
  change (∑ p, ((∑ z, f z * conj (F z p)) / N) * F x p) = f x
  calc
    _ = (∑ z, f z * ∑ p, F x p * conj (F z p)) / N := by
      simp_rw [div_mul_eq_mul_div, sum_mul, mul_sum]
      rw [← sum_div, sum_comm]
      apply congrArg (· / N)
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem x (mem_univ _)]
      · simp_rw [he]
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact mul_div_cancel_right₀ _ hN
      · intro z _ hz
        rw [ho z hz, mul_zero]
end CyclicBH

namespace CyclicBH
open Filter Topology

lemma rootLimit (A C : ℝ) (hA : 0 < A) :
    Filter.Tendsto (fun d : ℕ =>
      (Real.exp (C * Real.sqrt ((d:ℝ) * Real.log (2*(d:ℝ)+1))) * A) ^ (1 / (d:ℝ)))
      Filter.atTop (nhds 1) := by
  have hn : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnd : Tendsto (fun d : ℕ => 2 * (d : ℝ) + 1) atTop atTop :=
    (hn.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun d : ℕ => Real.log (2 * (d : ℝ) + 1) / d) atTop (𝓝 0) := by
    apply ((Real.tendsto_pow_log_div_mul_add_atTop (1/2) (-1/2) 1 (by norm_num)).comp hnd).congr'
    filter_upwards with d
    simp only [Function.comp_apply, pow_one]
    congr 1
    ring
  have hconst : Tendsto (fun d : ℕ => Real.log A / (d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have he := ((hlog.sqrt.const_mul C).add hconst).rexp
  rw [Real.sqrt_zero, mul_zero, add_zero, Real.exp_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log (2 * (d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hs : Real.sqrt (Real.log (2 * (d : ℝ) + 1) / d) =
      Real.sqrt ((d:ℝ) * Real.log (2*(d:ℝ)+1)) / d := by
    rw [show Real.log (2 * (d : ℝ) + 1) / d =
        (d:ℝ) * Real.log (2*(d:ℝ)+1) / (d:ℝ)^2 by field_simp,
      Real.sqrt_div (mul_nonneg hd'.le hl), Real.sqrt_sq hd'.le]
  simp only [hs, Real.rpow_def_of_pos (mul_pos (Real.exp_pos _) hA),
    Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp]
  congr 1
  ring

end CyclicBH

namespace CyclicBH
open Finset
variable (q : ℕ) [NeZero q]

theorem allDegrees (n d : ℕ) (hd : 0 < d) : BH (cyc q) n d (bound q q d) := by
  by_cases h : 2 ≤ d
  · simpa only [ZMod.card] using subexponentialBH (cyc q) (cyc_inj q) (cyc_zero q)
      (cyc_add q) (cyc_norm q) n d h
  have hd1 : d = 1 := by omega
  subst d
  intro a hs M hM hf
  have H := initial (cyc q) (cyc_inj q) (cyc_zero q) (cyc_add q) (cyc_norm q) n a hs M hM hf
  rw [ZMod.card] at H
  refine H.trans (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right ?_ hM.le) (by positivity))
  unfold bound
  apply le_mul_of_one_le_left (by positivity)
  apply Real.one_le_exp_iff.mpr
  have hl : 0 ≤ Real.log ((q : ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
  positivity

/-- Interaction order, with normalized Fourier coefficients and the supremum norm. -/
theorem cyclicInteraction {n d : ℕ} (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → (supp p).card ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      bound q q d * ‖f‖ := by
  have hp : 0 < 2*(d : ℝ)/(d+1) := by positivity
  by_cases h : f = 0
  · subst f
    simp [fourier, Real.zero_rpow hp.ne']; rw [Real.zero_rpow (by positivity)]
  have hh := allDegrees q n d hd (fourier (cyc q) f) hs ‖f‖ (norm_pos_iff.mpr h)
    (fun z => by
      rw [fourierInversion (cyc q) (cyc_inj q) (cyc_add q) (cyc_norm q)
        (fun a b => by unfold cyc; rw [mul_comm a b]) f z]
      exact norm_le_pi_norm f z)
  have hnn : 0 ≤ bound q q d * ‖f‖ := by unfold bound; positivity
  exact (Real.rpow_le_rpow (sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    hh (inv_pos.mpr hp).le).trans_eq (Real.rpow_rpow_inv hnn hp.ne')

theorem cyclicTotalDegree {n d : ℕ} (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → ∑ i, (p i).val ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      bound q q d * ‖f‖ := by
  apply cyclicInteraction q hd f
  intro p h
  refine le_trans ?_ (hs p h)
  calc
    (supp p).card = ∑ _i ∈ supp p, 1 := by simp
    _ ≤ ∑ i ∈ supp p, (p i).val := by
      apply sum_le_sum
      intro i hi
      exact Nat.pos_of_ne_zero (fun he => (mem_filter.mp hi).2 ((ZMod.val_eq_zero _).mp he))
    _ ≤ ∑ i, (p i).val := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

omit [NeZero q] in
theorem boundRoot (k : ℕ) :
    Filter.Tendsto (fun d : ℕ => (bound q k d) ^ (1 / (d:ℝ))) Filter.atTop (nhds 1) :=
  rootLimit (1+4*(k : ℝ)*q) (100+30*Real.log ((q:ℝ)+2)) (by positivity)

end CyclicBH
#print axioms CyclicBH.cyclicInteraction
#print axioms CyclicBH.cyclicTotalDegree
#print axioms CyclicBH.boundRoot

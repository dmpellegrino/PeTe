import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Real-power estimates in the reflection lemma

Pellegrino–Teixeira, arXiv:2610.36887.  This module closes the
scalar power estimates and the nonprogression threshold from the
explicit reflection-distance inequality. The latter is an analytic
input here; this module does not claim to prove its Fourier origin.
-/

open scoped BigOperators

namespace BHProgressions.ReflectionPower

/-- An elementary alternative to the mean-value theorem in the
proof: cube both sides and use the fourth-power polynomial inequality. -/
theorem eta_le_two_mul (u s : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hs : 3/4 ≤ s) :
    (1+u) ^ (1/s) - 1 ≤ 2*u := by
  have hs0 : 0 < s := by linarith
  have hx : 0 ≤ 1+u := by linarith
  have hy : 0 ≤ 1+2*u := by linarith
  have hbase : 1 ≤ 1+u := by linarith
  have hexp : 1/s ≤ 4/3 := (div_le_iff₀ hs0).2 (by linarith)
  have hm := mul_nonneg (pow_nonneg hu 3) (sub_nonneg.mpr hu1)
  have hpoly : (1+u)^4 ≤ (1+2*u)^3 := by
    nlinarith [sq_nonneg u, pow_nonneg hu 3]
  have hpow : ((1+u) ^ (4/3 : ℝ)) ^ (3 : ℝ) ≤
      (1+2*u) ^ (3 : ℝ) := by
    calc
      ((1+u) ^ (4/3 : ℝ)) ^ (3 : ℝ) =
          (1+u) ^ ((4/3 : ℝ)*3) := (Real.rpow_mul hx _ _).symm
      _ = (1+u)^4 := by
        rw [show (4/3 : ℝ)*3 = 4 by norm_num]
        exact Real.rpow_natCast _ 4
      _ ≤ (1+2*u)^3 := hpoly
      _ = (1+2*u) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
  have hcub : (1+u) ^ (4/3 : ℝ) ≤ 1+2*u :=
    (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy
      (by norm_num : (0 : ℝ) < 3)).1 hpow
  have hmon : (1+u) ^ (1/s) ≤ (1+u) ^ (4/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hbase hexp
  linarith [hmon.trans hcub]

/-- Hölder on a finite set, with the constant weight one and
conjugate exponent 1/s. -/
theorem holder_sum_power {ι : Type*} (I : Finset ι)
    (a : ι → ℝ) (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ I, (a i)^s) ≤ (I.card : ℝ)^(1-s) * (∑ i ∈ I, a i)^s := by
  have hp : 1 ≤ 1/s := (le_div_iff₀ hs0).2 (by simpa using hs1)
  have hinv : (1/s)⁻¹ = s := by simp [one_div]
  have hcancel : s*(1/s) = 1 := by field_simp [ne_of_gt hs0]
  have hpow : ∀ i, ((a i)^s)^(1/s) = a i := by
    intro i
    rw [← Real.rpow_mul (ha i), hcancel, Real.rpow_one]
  have H := Real.inner_le_weight_mul_Lp_of_nonneg I hp
    (fun _ => (1 : ℝ)) (fun i => (a i)^s)
    (fun _ => zero_le_one) (fun i => Real.rpow_nonneg (ha i) s)
  simpa only [one_mul, hinv, hpow, Finset.sum_const, nsmul_eq_mul, mul_one] using H

/-- For a mass at most one, the general Hölder estimate is bounded
by J^(1/4) t^(3/4), for exponents at least 3/4. -/
theorem holder_quarter_estimate {ι : Type*} (I : Finset ι)
    (a : ι → ℝ) (J t s : ℝ) (hJ : 1 ≤ J)
    (hcard : (I.card : ℝ) ≤ J)
    (hs : 3/4 ≤ s) (hs1 : s ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (htsum : t = ∑ i ∈ I, a i) (ht1 : t ≤ 1) :
    (∑ i ∈ I, (a i)^s) ≤ J^(1/4 : ℝ) * t^(3/4 : ℝ) := by
  have hs0 : 0 < s := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have ht0 : 0 ≤ t := by
    rw [htsum]
    exact Finset.sum_nonneg fun i _ => ha i
  have H := holder_sum_power I a s hs0 hs1 ha
  rw [← htsum] at H
  calc
    (∑ i ∈ I, (a i)^s) ≤ (I.card : ℝ)^(1-s)*t^s := H
    _ ≤ J^(1-s)*t^s :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) hcard (by linarith))
        (Real.rpow_nonneg ht0 _)
    _ ≤ J^(1/4 : ℝ)*t^(3/4 : ℝ) :=
      mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hJ (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by norm_num) hs)
        (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg hJ0 _)

/-- The smallness regime for the contradiction implies t ≤ 1/J. -/
theorem small_mass_le_inv (J t : ℝ) (hJ : 1 ≤ J)
    (ht : t < 1/(16*J^3)) : t ≤ 1/J := by
  have hJ0 : 0 < J := by linarith
  have hJ2 : 1 ≤ J^2 := by nlinarith [sq_nonneg (J-1)]
  have hm := mul_nonneg hJ0.le (sub_nonneg.mpr hJ2)
  have hD : J ≤ 16*J^3 := by nlinarith
  have hA : 0 < 16*J^3 := by positivity
  have hfrac : 1/(16*J^3) ≤ 1/J :=
    (div_le_div_iff₀ hA hJ0).2 (by linarith)
  exact ht.le.trans hfrac

/-- A convenient consequence of the smallness regime, adequate
for applying the eta estimate. -/
theorem quarter_mass_le_one (J t : ℝ) (hJ : 1 ≤ J)
    (ht : 0 ≤ t) (htJ : t ≤ 1/J) :
    J^(1/4 : ℝ)*t^(3/4 : ℝ) ≤ 1 := by
  have hJ0 : 0 < J := by linarith
  calc
    J^(1/4 : ℝ)*t^(3/4 : ℝ) ≤ J^(1/4 : ℝ)*(1/J)^(3/4 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht htJ (by norm_num))
        (Real.rpow_nonneg hJ0.le _)
    _ = J^(1/4 : ℝ)/J^(3/4 : ℝ) := by
      rw [Real.div_rpow zero_le_one hJ0.le, Real.one_rpow]
      simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_iff₀ (Real.rpow_pos_of_pos hJ0 _)).2 (by
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_le hJ (by norm_num))

/-- The exact multiplication of the powers of J in the reflection
estimate. -/
theorem sqrt_mul_quarter (J : ℝ) (hJ : 0 < J) :
    Real.sqrt J * J^(1/4 : ℝ) = J^(3/4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hJ]
  congr 1; norm_num

/-- Once u is at most one, the scalar reflection-distance bound
implies its advertised simplified power estimate. -/
theorem simplify_reflection (J t u s : ℝ) (hJ : 0 < J)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hs : 3/4 ≤ s)
    (hub : u ≤ J^(1/4 : ℝ)*t^(3/4 : ℝ))
    (hreflect : Real.sqrt t ≤ Real.sqrt J * ((1+u)^(1/s)-1)) :
    Real.sqrt t ≤ 2*J^(3/4 : ℝ)*t^(3/4 : ℝ) := by
  have h_eta := eta_le_two_mul u s hu hu1 hs
  have h_sqrt := Real.sqrt_nonneg J
  calc
    Real.sqrt t ≤ Real.sqrt J * ((1+u)^(1/s)-1) := hreflect
    _ ≤ Real.sqrt J * (2*u) := mul_le_mul_of_nonneg_left h_eta h_sqrt
    _ ≤ Real.sqrt J * (2*(J^(1/4 : ℝ)*t^(3/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) h_sqrt
    _ = 2*(Real.sqrt J*J^(1/4 : ℝ))*t^(3/4 : ℝ) := by ring
    _ = 2*J^(3/4 : ℝ)*t^(3/4 : ℝ) := by rw [sqrt_mul_quarter J hJ]

/-- Scalar lower bound. Standalone copy of the fourth-root argument
so this module can be checked without building a local import. -/
theorem scalar_lower_of_reflection (J t : ℝ) (hJ : 0 < J) (ht : 0 < t)
    (h : Real.sqrt t ≤ 2*J^(3/4 : ℝ)*t^(3/4 : ℝ)) :
    1/(16*J^3) ≤ t := by
  let r := J^(1/4 : ℝ)
  let w := t^(1/4 : ℝ)
  have hw : 0 < w := Real.rpow_pos_of_pos ht _
  have hr4 : r^4 = J := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hJ.le]
    rw [show (1/4 : ℝ)*((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hw4 : w^4 = t := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast ht.le]
    rw [show (1/4 : ℝ)*((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hr3 : r^3 = J^(3/4 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hJ.le]
    congr 1; norm_num
  have hw3 : w^3 = t^(3/4 : ℝ) := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1; norm_num
  have hw2 : w^2 = Real.sqrt t := by
    dsimp [w]
    rw [← Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have hrew : w^2 ≤ 2*r^3*w^3 := by
    simpa only [hw2, hr3, hw3] using h
  have hwpos : 0 < w^2 := by positivity
  have hmul : 1 ≤ 2*r^3*w := by
    by_contra! hn
    have hh := mul_lt_mul_of_pos_right hn hwpos
    nlinarith
  have h4 : (1 : ℝ)^4 ≤ (2*r^3*w)^4 := by
    exact pow_le_pow_left₀ (by norm_num) hmul 4
  have hident : (2*r^3*w)^4 = 16*J^3*t := by
    calc
      (2*r^3*w)^4 = 16*(r^4)^3*w^4 := by ring
      _ = 16*J^3*t := by rw [hr4, hw4]
  rw [hident] at h4
  apply (div_le_iff₀ (show 0 < 16*J^3 by positivity)).2
  nlinarith

/-- The lower threshold follows from the finite coefficient masses
and the analytic reflection-distance bound, without assuming any
of the intermediate scalar estimates. -/
theorem nonprogression_mass_lower {ι : Type*} (I : Finset ι) (a : ι → ℝ)
    (J t u s : ℝ) (hJ : 1 ≤ J) (hcard : (I.card : ℝ) ≤ J)
    (hs : 3/4 ≤ s) (hs1 : s ≤ 1) (ha : ∀ i, 0 ≤ a i)
    (ht : 0 < t) (htsum : t = ∑ i ∈ I, a i)
    (husum : u = ∑ i ∈ I, (a i)^s)
    (hreflect : Real.sqrt t ≤ Real.sqrt J * ((1+u)^(1/s)-1)) :
    1/(16*J^3) ≤ t := by
  by_contra! hsmall
  have hJ0 : 0 < J := by linarith
  have h_inv : t ≤ 1/J := small_mass_le_inv J t hJ hsmall
  have h_inv_one : 1/J ≤ 1 := (div_le_iff₀ hJ0).2 (by linarith)
  have ht1 : t ≤ 1 := h_inv.trans h_inv_one
  have hu0 : 0 ≤ u := by
    rw [husum]
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (ha i) s
  have h_u : u ≤ J^(1/4 : ℝ)*t^(3/4 : ℝ) := by
    rw [husum]
    exact holder_quarter_estimate I a J t s hJ hcard hs hs1 ha htsum ht1
  have hu1 : u ≤ 1 := h_u.trans (quarter_mass_le_one J t hJ ht.le h_inv)
  have hsimp := simplify_reflection J t u s hJ0 hu0 hu1 hs h_u hreflect
  exact (not_lt_of_ge (scalar_lower_of_reflection J t hJ0 ht hsimp)) hsmall

end BHProgressions.ReflectionPower

#print axioms BHProgressions.ReflectionPower.eta_le_two_mul
#print axioms BHProgressions.ReflectionPower.holder_sum_power
#print axioms BHProgressions.ReflectionPower.holder_quarter_estimate
#print axioms BHProgressions.ReflectionPower.small_mass_le_inv
#print axioms BHProgressions.ReflectionPower.quarter_mass_le_one
#print axioms BHProgressions.ReflectionPower.sqrt_mul_quarter
#print axioms BHProgressions.ReflectionPower.simplify_reflection
#print axioms BHProgressions.ReflectionPower.scalar_lower_of_reflection
#print axioms BHProgressions.ReflectionPower.nonprogression_mass_lower

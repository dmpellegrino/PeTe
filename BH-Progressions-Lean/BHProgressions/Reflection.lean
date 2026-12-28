import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Reflection at a maximal coefficient

Initial combinatorial and scalar lemmas for Pellegrino–Teixeira,
arXiv:2610.36887.  The Fourier-coefficient estimate and its analytic
hypotheses are not established here.
-/

open scoped BigOperators

namespace BHProgressions.Reflection

/-- The nonzero translated support of a monomial support. -/
def translatedNonzero {G : Type*} [AddCommGroup G]
    (S : Set G) (a : G) : Set G :=
  {b | b ≠ 0 ∧ a + b ∈ S}

/-- Whether a support has a nontrivial arithmetic progression centred at a. -/
def IsCenter {G : Type*} [AddCommGroup G] (S : Set G) (a : G) : Prop :=
  ∃ b : G, b ≠ 0 ∧ a + b ∈ S ∧ a - b ∈ S

theorem center_iff_reflected_pair {G : Type*} [AddCommGroup G]
    (S : Set G) (a : G) :
    IsCenter S a ↔
      ∃ b : G, b ∈ translatedNonzero S a ∧ -b ∈ translatedNonzero S a := by
  constructor
  · rintro ⟨b, hb, hp, hm⟩
    refine ⟨b, ⟨hb, hp⟩, ?_⟩
    exact ⟨by simpa using hb, by simpa only [sub_eq_add_neg] using hm⟩
  · rintro ⟨b, hb, hm⟩
    exact ⟨b, hb.1, hb.2, by simpa only [sub_eq_add_neg] using hm.2⟩

/-- If the centre does not belong to a progression, then none of the
nonzero translated frequencies has its negative in that support. -/
theorem no_center_no_reflected_pair {G : Type*} [AddCommGroup G]
    (S : Set G) (a : G) (ha : ¬ IsCenter S a) :
    ∀ b ∈ translatedNonzero S a, -b ∉ translatedNonzero S a := by
  intro b hb hneg
  exact ha ((center_iff_reflected_pair S a).2 ⟨b, hb, hneg⟩)

/-- In the absence of reflected pairs, an antisymmetric coefficient
vector with the stated support is necessarily zero. -/
theorem antisymm_zero_of_no_pairs {G : Type*} [AddCommGroup G]
    (S : Set G) (b : G → ℂ)
    (hno : ∀ k ∈ S, -k ∉ S)
    (hzero : ∀ k ∉ S, b k = 0)
    (hanti : ∀ k ∈ S, b (-k) = -star (b k)) :
    ∀ k, b k = 0 := by
  intro k
  by_cases hk : k ∈ S
  · have h : -star (b k) = 0 :=
      (hanti k hk).symm.trans (hzero (-k) (hno k hk))
    have h' : star (b k) = 0 := neg_eq_zero.mp h
    simpa using congrArg (fun z : ℂ => star z) h'
  · exact hzero k hk

/-- Completing the square for a reflected pair written in real
coordinates: b_beta = a + i*b, b_{-beta} = c + i*d,
and v = x + i*y. -/
theorem reflected_pair_sq (a b c d x y : ℝ) :
    (a-x)^2 + (b-y)^2 + (c+x)^2 + (d-y)^2 =
    2*((x-(a-c)/2)^2 + (y-(b+d)/2)^2) +
      ((a+c)^2 + (b-d)^2)/2 := by
  ring

/-- The lower bound for every choice of a correcting reflected pair. -/
theorem reflected_pair_lower (a b c d x y : ℝ) :
    ((a+c)^2 + (b-d)^2)/2 ≤
      (a-x)^2 + (b-y)^2 + (c+x)^2 + (d-y)^2 := by
  rw [reflected_pair_sq]
  nlinarith [sq_nonneg (x-(a-c)/2), sq_nonneg (y-(b+d)/2)]

/-- The minimising reflected pair is the explicitly given midpoint. -/
theorem reflected_pair_attained (a b c d : ℝ) :
    ∃ x y : ℝ, (a-x)^2 + (b-y)^2 + (c+x)^2 + (d-y)^2 =
      ((a+c)^2 + (b-d)^2)/2 := by
  exact ⟨(a-c)/2, (b+d)/2, by ring⟩

/-- For a coordinate whose negative is absent, the reflection bound
is already a bound on its own modulus. -/
theorem unpaired_bound {G : Type*} [AddCommGroup G]
    (S : Set G) (b : G → ℂ) (k : G) (eta : ℝ)
    (hzero : ∀ j ∉ S, b j = 0) (hk : -k ∉ S)
    (h : ‖b k + star (b (-k))‖ ≤ eta) :
    ‖b k‖ ≤ eta := by
  simpa [hzero (-k) hk] using h

/-- Summing coordinatewise squared bounds gives the mass estimate
needed in the unpaired case. -/
theorem squared_mass_bound {ι : Type*} (I : Finset ι) (b : ι → ℂ)
    (eta : ℝ) (heta : 0 ≤ eta)
    (h : ∀ k ∈ I, ‖b k‖ ≤ eta) :
    (∑ k ∈ I, ‖b k‖^2) ≤ (I.card : ℝ)*eta^2 := by
  calc
    (∑ k ∈ I, ‖b k‖^2) ≤ ∑ k ∈ I, eta^2 := by
      apply Finset.sum_le_sum
      intro k hk
      have h1 := h k hk
      have h2 := mul_nonneg (sub_nonneg.mpr h1) (add_nonneg heta (norm_nonneg (b k)))
      nlinarith
    _ = (I.card : ℝ)*eta^2 := by simp [nsmul_eq_mul]

/-- Algebraic fourth-root reduction: s^4 = t, r^4 = J. This avoids
any division by a possibly zero coefficient. -/
theorem lower_bound_of_fourth_roots (J t r s : ℝ)
    (hJ : 0 < J) (hs : 0 < s)
    (hr4 : r^4 = J) (hs4 : s^4 = t)
    (h : s^2 ≤ 2*r^3*s^3) :
    1/(16*J^3) ≤ t := by
  have hs2 : 0 < s^2 := by positivity
  have hmul : 1 ≤ 2*r^3*s := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_right hn hs2
    nlinarith
  have h4 : (1 : ℝ)^4 ≤ (2*r^3*s)^4 := by
    exact pow_le_pow_left₀ (by norm_num) hmul 4
  have hp : (2*r^3*s)^4 = 16*J^3*t := by
    calc
      (2*r^3*s)^4 = 16*(r^4)^3*s^4 := by ring
      _ = 16*J^3*t := by rw [hr4, hs4]
  rw [hp] at h4
  have hA : 0 < 16*J^3 := by positivity
  apply (div_le_iff₀ hA).2
  nlinarith

/-- Conversion of ordinary powers of the positive fourth root
into real powers. -/
theorem quarter_root_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    (Real.rpow x (1/4))^n = Real.rpow x ((1/4) * (n : ℝ)) := by
  change (x^(1/4:ℝ))^n = x^((1/4:ℝ)*(n:ℝ))
  exact (Real.rpow_mul_natCast hx (1/4) n).symm

/-- Nonprogression scalar estimate in the notation of the reflection
lemma: sqrt t ≤ 2 J^(3/4) t^(3/4) forces t ≥ 1/(16 J^3). -/
theorem lower_bound_of_reflection (J t : ℝ) (hJ : 0 < J) (ht : 0 < t)
    (h : Real.sqrt t ≤ 2 * Real.rpow J (3/4) * Real.rpow t (3/4)) :
    1/(16*J^3) ≤ t := by
  let r := J^(1/4 : ℝ)
  let s := t^(1/4 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hr4 : r^4 = J := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hJ.le]
    rw [show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hs4 : s^4 = t := by
    dsimp [s]
    rw [← Real.rpow_mul_natCast ht.le]
    rw [show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hr3 : r^3 = J^(3/4:ℝ) := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hJ.le]
    congr 1
    norm_num
  have hs3 : s^3 = t^(3/4:ℝ) := by
    dsimp [s]
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    norm_num
  have hs2 : s^2 = Real.sqrt t := by
    dsimp [s]
    rw [← Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  apply lower_bound_of_fourth_roots J t r s hJ hs hr4 hs4
  rw [hs2, hr3, hs3]
  exact h

/-- Passing from the normalized relative squared mass t to the
original mass t/(1+t). -/
theorem normalized_lower (J t : ℝ) (hJ : 0 < J) (ht : 0 ≤ t)
    (h : 1/(16*J^3) ≤ t) :
    1/(16*J^3+1) ≤ t/(1+t) := by
  have hA : 0 < 16*J^3 := by positivity
  have hB : 0 < 16*J^3+1 := by positivity
  have hC : 0 < 1+t := by positivity
  apply (div_le_div_iff₀ hB hC).2
  have hx := (div_le_iff₀ hA).1 h
  nlinarith

/-- Combining the scalar reflection and normalization steps yields the
threshold from the reflection lemma. -/
theorem normalized_lower_of_reflection (J t : ℝ) (hJ : 0 < J) (ht : 0 < t)
    (h : Real.sqrt t ≤ 2 * Real.rpow J (3/4) * Real.rpow t (3/4)) :
    1/(16*J^3+1) ≤ t/(1+t) :=
  normalized_lower J t hJ ht.le (lower_bound_of_reflection J t hJ ht h)

end BHProgressions.Reflection

#print axioms BHProgressions.Reflection.center_iff_reflected_pair
#print axioms BHProgressions.Reflection.no_center_no_reflected_pair
#print axioms BHProgressions.Reflection.antisymm_zero_of_no_pairs
#print axioms BHProgressions.Reflection.reflected_pair_sq
#print axioms BHProgressions.Reflection.reflected_pair_lower
#print axioms BHProgressions.Reflection.reflected_pair_attained
#print axioms BHProgressions.Reflection.unpaired_bound
#print axioms BHProgressions.Reflection.squared_mass_bound
#print axioms BHProgressions.Reflection.lower_bound_of_fourth_roots
#print axioms BHProgressions.Reflection.quarter_root_pow
#print axioms BHProgressions.Reflection.lower_bound_of_reflection
#print axioms BHProgressions.Reflection.normalized_lower
#print axioms BHProgressions.Reflection.normalized_lower_of_reflection

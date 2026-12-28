import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
Finite Fourier averaging ingredients for the exposed-pair estimate of
Pellegrino–Teixeira, arXiv:2610.36887.
All weights, orthogonality identities and energy-expansion assumptions
are explicit parameters. Realizing them with roots of unity and the
given multivariate polynomial is a separate bridge.
-/
open scoped BigOperators

namespace BHProgressions.Fourier

/-- Complex weighted finite average. -/
noncomputable def avg {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f : Ω → ℂ) : ℂ :=
  ∑ t ∈ T, (w t : ℂ) * f t

theorem avg_congr {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f g : Ω → ℂ) (h : ∀ t ∈ T, f t = g t) :
    avg T w f = avg T w g := by
  unfold avg
  apply Finset.sum_congr rfl
  intro t ht
  rw [h t ht]

theorem avg_mul_left {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (c : ℂ) (f : Ω → ℂ) :
    avg T w (fun t => c * f t) = c * avg T w f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  ring

theorem avg_sub {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f g : Ω → ℂ) :
    avg T w (fun t => f t - g t) = avg T w f - avg T w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_sum {Ω I : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (S : Finset I) (f : I → Ω → ℂ) :
    avg T w (fun t => ∑ i ∈ S, f i t) =
      ∑ i ∈ S, avg T w (f i) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A character with a nontrivial translation multiplier has zero sum.
The permutation σ can be a translation on a finite group. -/
theorem character_sum_zero {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (χ : Ω → ℂ) (c : ℂ) (hc : c ≠ 1)
    (hshift : ∀ t, χ (σ t) = c * χ t) :
    ∑ t : Ω, χ t = 0 := by
  classical
  have hperm := Equiv.sum_comp σ χ
  have hmul : c * (∑ t : Ω, χ t) = ∑ t : Ω, χ t := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ t : Ω, χ (σ t) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (hshift t).symm
      _ = _ := hperm
  have hz : (c - 1) * (∑ t : Ω, χ t) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

/-- Constant weights preserve the zero average of such a character. -/
theorem uniform_character_avg_zero {Ω : Type*} [Fintype Ω]
    (σ : Ω ≃ Ω) (χ : Ω → ℂ) (c : ℂ) (hc : c ≠ 1)
    (hshift : ∀ t, χ (σ t) = c * χ t) (r : ℝ) :
    avg Finset.univ (fun _ => r) χ = 0 := by
  classical
  unfold avg
  rw [← Finset.mul_sum, character_sum_zero σ χ c hc hshift, mul_zero]

/-- Finite counterpart of the integral bound for a nonnegative deficit
times a unimodular character. -/
theorem deficit_avg_bound {Ω : Type*} (T : Finset Ω) (w D : Ω → ℝ)
    (χ : Ω → ℂ) (hw : ∀ t ∈ T, 0 ≤ w t)
    (hD : ∀ t ∈ T, 0 ≤ D t) (hχ : ∀ t ∈ T, ‖χ t‖ = 1) :
    ‖avg T w (fun t => (D t : ℂ) * χ t)‖ ≤
      ∑ t ∈ T, w t * D t := by
  unfold avg
  calc
    _ ≤ ∑ t ∈ T, ‖(w t : ℂ) * ((D t : ℂ) * χ t)‖ :=
      norm_sum_le _ _
    _ = ∑ t ∈ T, w t * D t := by
      apply Finset.sum_congr rfl
      intro t ht
      simp [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw t ht), abs_of_nonneg (hD t ht), hχ t ht]

/-- Coefficient extraction from a double finite expansion, using a given
character orthogonality identity. -/
theorem extract_pair_coefficient {Ω G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset Ω) (w : Ω → ℝ) (S : Finset G) (a : G → ℂ)
    (B : G → G → Ω → ℂ) (χ : Ω → ℂ) (δ : G)
    (horth : ∀ x ∈ S, ∀ y ∈ S,
      avg T w (fun t => B x y t * χ t) =
        (if x - y = δ then 1 else 0)) :
    avg T w (fun t => (∑ x ∈ S, ∑ y ∈ S, a x * star (a y) * B x y t) * χ t) =
      ∑ x ∈ S, ∑ y ∈ S, if x - y = δ then a x * star (a y) else 0 := by
  calc
    _ = avg T w (fun t => ∑ x ∈ S, ∑ y ∈ S,
          (a x * star (a y)) * (B x y t * χ t)) := by
        apply avg_congr
        intro t ht
        simp only [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        ring
    _ = ∑ x ∈ S, ∑ y ∈ S,
          avg T w (fun t => (a x * star (a y)) * (B x y t * χ t)) := by
        rw [avg_sum]
        apply Finset.sum_congr rfl
        intro x hx
        rw [avg_sum]
    _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        rw [avg_mul_left, horth x hx y hy]
        split <;> simp_all

/-- The exposed-pair analytic inequality on a normalized finite average.
E is the polynomial's energy at each test point, and B is an upper bound.
When a separate coefficient extraction identity gives
avg(Eχ) = a_hi * star(a_lo), this is precisely the desired deficit
estimate with weighted mean energy. -/
theorem exposed_pair_finite {Ω : Type*} (T : Finset Ω) (w E : Ω → ℝ)
    (B : ℝ) (χ : Ω → ℂ) (coeff : ℂ)
    (hw : ∀ t ∈ T, 0 ≤ w t)
    (hbound : ∀ t ∈ T, E t ≤ B)
    (hχ : ∀ t ∈ T, ‖χ t‖ = 1)
    (hnorm : ∑ t ∈ T, w t = 1)
    (hzero : avg T w χ = 0)
    (hcoeff : avg T w (fun t => (E t : ℂ) * χ t) = coeff) :
    (∑ t ∈ T, w t * E t) + ‖coeff‖ ≤ B := by
  have hdef : avg T w (fun t => ((B - E t : ℝ) : ℂ) * χ t) = -coeff := by
    calc
      _ = avg T w (fun t => (B : ℂ) * χ t - (E t : ℂ) * χ t) := by
        apply avg_congr
        intro t ht
        push_cast
        ring
      _ = (B : ℂ) * avg T w χ - avg T w (fun t => (E t : ℂ) * χ t) := by
        rw [avg_sub, avg_mul_left]
      _ = -coeff := by rw [hzero, hcoeff, mul_zero, zero_sub]
  have hD : ∀ t ∈ T, 0 ≤ B - E t :=
    fun t ht => sub_nonneg.mpr (hbound t ht)
  have h := deficit_avg_bound T w (fun t => B - E t) χ hw hD hχ
  rw [hdef, norm_neg] at h
  have hmass : (∑ t ∈ T, w t * (B - E t)) =
      B - ∑ t ∈ T, w t * E t := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]
  rw [hmass] at h
  linarith

end BHProgressions.Fourier

#print axioms BHProgressions.Fourier.avg_congr
#print axioms BHProgressions.Fourier.avg_mul_left
#print axioms BHProgressions.Fourier.avg_sub
#print axioms BHProgressions.Fourier.avg_sum
#print axioms BHProgressions.Fourier.character_sum_zero
#print axioms BHProgressions.Fourier.uniform_character_avg_zero
#print axioms BHProgressions.Fourier.deficit_avg_bound
#print axioms BHProgressions.Fourier.extract_pair_coefficient
#print axioms BHProgressions.Fourier.exposed_pair_finite

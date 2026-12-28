import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Fourier extraction for the reflection estimate

Pellegrino–Teixeira, arXiv:2610.36887. This module computes the
reflected coefficient of eta/2 - Re F by finite summation, and proves its
bound from positivity. Orthogonality is required only for the finite
set of frequencies involved, not all frequencies of an infinite group.
-/
open scoped BigOperators

namespace BHProgressions.ReflectionFourier

noncomputable def avg {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f : Ω → ℂ) : ℂ :=
  ∑ x ∈ T, (w x : ℂ) * f x

theorem avg_congr {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f g : Ω → ℂ) (h : ∀ x ∈ T, f x = g x) :
    avg T w f = avg T w g := by
  unfold avg
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx]

theorem avg_mul_left {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (c : ℂ) (f : Ω → ℂ) :
    avg T w (fun x => c*f x) = c*avg T w f := by
  unfold avg
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem avg_add {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f g : Ω → ℂ) :
    avg T w (fun x => f x + g x) = avg T w f + avg T w g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f g : Ω → ℂ) :
    avg T w (fun x => f x - g x) = avg T w f - avg T w g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_sum {Ω G : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (S : Finset G) (f : G → Ω → ℂ) :
    avg T w (fun x => ∑ ν ∈ S, f ν x) =
      ∑ ν ∈ S, avg T w (f ν) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_star {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (f : Ω → ℂ) :
    star (avg T w f) = avg T w (fun x => star (f x)) := by
  unfold avg
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp

theorem avg_real {Ω : Type*} (T : Finset Ω) (w D : Ω → ℝ) :
    avg T w (fun x => (D x : ℂ)) = ((∑ x ∈ T, w x * D x : ℝ) : ℂ) := by
  unfold avg
  change (∑ x ∈ T, (w x : ℂ)*(D x : ℂ)) =
    Complex.ofRealHom (∑ x ∈ T, w x * D x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  exact (map_mul Complex.ofRealHom _ _).symm

theorem avg_one {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (h : ∑ x ∈ T, w x = 1) :
    avg T w (fun _ => 1) = 1 := by
  have ha := avg_real T w (fun _ => 1)
  simpa [h] using ha

/-- The finite trigonometric polynomial with prescribed coefficient support. -/
noncomputable def trig {Ω G : Type*} (S : Finset G)
    (b : G → ℂ) (χ : G → Ω → ℂ) (x : Ω) : ℂ :=
  ∑ ν ∈ S, b ν * χ ν x

/-- Recover a coefficient using finite character orthogonality.
The coefficient function has been extended by zero off its support. -/
theorem extract_coefficient {Ω G : Type*} [DecidableEq G]
    (T : Finset Ω) (w : Ω → ℝ) (S : Finset G)
    (b : G → ℂ) (χ : G → Ω → ℂ) (δ : G)
    (hb : ∀ ν ∉ S, b ν = 0)
    (horth : ∀ ν ∈ S, avg T w (fun x => χ ν x * star (χ δ x)) =
      if ν = δ then 1 else 0) :
    avg T w (fun x => trig S b χ x * star (χ δ x)) = b δ := by
  calc
    _ = avg T w (fun x => ∑ ν ∈ S, b ν * (χ ν x * star (χ δ x))) := by
      apply avg_congr
      intro x hx
      simp only [trig, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ν hν => by ring
    _ = ∑ ν ∈ S, avg T w (fun x => b ν * (χ ν x * star (χ δ x))) :=
      avg_sum T w S _
    _ = ∑ ν ∈ S, if ν = δ then b ν else 0 := by
      apply Finset.sum_congr rfl
      intro ν hν
      rw [avg_mul_left, horth ν hν]
      split <;> simp
    _ = if δ = δ then b δ else 0 := by
      apply Finset.sum_eq_single δ
      · intro ν hν hne
        simp [hne]
      · intro hδ
        simp [hb δ hδ]
    _ = b δ := by simp

/-- Character inversion converts the conjugated trigonometric
polynomial's coefficient at β into the conjugate of its coefficient at -β. -/
theorem extract_conjugate_coefficient {Ω G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset Ω) (w : Ω → ℝ) (S : Finset G)
    (b : G → ℂ) (χ : G → Ω → ℂ) (β : G)
    (hb : ∀ ν ∉ S, b ν = 0)
    (hneg : ∀ x ∈ T, χ (-β) x = star (χ β x))
    (horth : ∀ ν ∈ S, avg T w (fun x => χ ν x * star (χ (-β) x)) =
      if ν = -β then 1 else 0) :
    avg T w (fun x => star (trig S b χ x) * star (χ β x)) =
      star (b (-β)) := by
  calc
    _ = avg T w (fun x => star (trig S b χ x * star (χ (-β) x))) := by
      apply avg_congr
      intro x hx
      rw [star_mul, star_star, hneg x hx, mul_comm]
    _ = star (avg T w (fun x => trig S b χ x * star (χ (-β) x))) :=
      (avg_star T w _).symm
    _ = star (b (-β)) := by rw [extract_coefficient T w S b χ (-β) hb horth]

/-- Positivity of the deficit H = eta/2 - Re F follows directly from
the pointwise squared-modulus bound. -/
theorem deficit_nonneg (z : ℂ) (η : ℝ) (h : ‖1+z‖^2 ≤ 1+η) :
    0 ≤ η/2 - z.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add] at h
  simp only [Complex.normSq_one, one_mul, Complex.conj_re] at h
  linarith [Complex.normSq_nonneg z]

/-- Compute the doubled weighted coefficient of the real deficit by
linearity and the identity 2 Re(F) = F + conj(F). -/
theorem twice_avg_deficit {Ω : Type*} (T : Finset Ω) (w : Ω → ℝ)
    (η : ℝ) (f χ : Ω → ℂ) :
    (2 : ℂ)*avg T w (fun x => ((η/2-(f x).re : ℝ) : ℂ)*χ x) =
      (η : ℂ)*avg T w χ -
        (avg T w (fun x => f x*χ x) + avg T w (fun x => star (f x)*χ x)) := by
  calc
    _ = avg T w (fun x => (2 : ℂ)*(((η/2-(f x).re : ℝ) : ℂ)*χ x)) :=
      (avg_mul_left T w 2 _).symm
    _ = avg T w (fun x => (η : ℂ)*χ x - (f x*χ x + star (f x)*χ x)) := by
      apply avg_congr
      intro x hx
      have hRe : (2 : ℂ)*((f x).re : ℂ) = f x + star (f x) := by
        have h := (Complex.add_conj (f x)).symm
        push_cast at h
        exact h
      have hscaled : (2 : ℂ)*((η/2-(f x).re : ℝ) : ℂ) =
          (η : ℂ) - (f x + star (f x)) := by
        push_cast
        rw [← hRe]
        ring
      calc
        _ = ((2 : ℂ)*((η/2-(f x).re : ℝ) : ℂ))*χ x := by ring
        _ = _ := by rw [hscaled]; ring
    _ = _ := by rw [avg_sub, avg_mul_left, avg_add]

/-- The norm of the average of a nonnegative real deficit times a
unimodular character is at most its scalar average. -/
theorem deficit_avg_bound {Ω : Type*} (T : Finset Ω) (w D : Ω → ℝ)
    (χ : Ω → ℂ) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hD : ∀ x ∈ T, 0 ≤ D x) (hχ : ∀ x ∈ T, ‖χ x‖ = 1) :
    ‖avg T w (fun x => (D x : ℂ)*χ x)‖ ≤
      ∑ x ∈ T, w x*D x := by
  unfold avg
  calc
    _ ≤ ∑ x ∈ T, ‖(w x : ℂ)*((D x : ℂ)*χ x)‖ := norm_sum_le _ _
    _ = ∑ x ∈ T, w x*D x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw x hx), abs_of_nonneg (hD x hx), hχ x hx]

/-- The average of the real deficit has mass eta/2 if the polynomial
has zero mean. -/
theorem deficit_mass {Ω : Type*} (T : Finset Ω)
    (w : Ω → ℝ) (η : ℝ) (f : Ω → ℂ)
    (hnorm : ∑ x ∈ T, w x = 1) (hf : avg T w f = 0) :
    (∑ x ∈ T, w x*(η/2-(f x).re)) = η/2 := by
  have hfstar : avg T w (fun x => star (f x)) = 0 := by
    rw [← avg_star, hf, star_zero]
  have H := twice_avg_deficit T w η f (fun _ => 1)
  simp only [mul_one, avg_one T w hnorm, hf, hfstar, zero_add, sub_zero] at H
  rw [avg_real] at H
  have HR : 2*(∑ x ∈ T, w x*(η/2-(f x).re)) = η := by
    exact_mod_cast H
  linarith

/-- Main finite reflection coefficient estimate. The orthogonality
hypothesis is restricted to source frequencies in S ∪ {0} and target
frequencies 0, β, -β. Thus it is realizable on sufficiently large grids. -/
theorem reflection_coefficient_bound {Ω G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (T : Finset Ω) (w : Ω → ℝ) (S : Finset G)
    (b : G → ℂ) (χ : G → Ω → ℂ) (β : G) (η : ℝ)
    (hβ : β ≠ 0) (hS : 0 ∉ S) (hb : ∀ ν ∉ S, b ν = 0)
    (hw : ∀ x ∈ T, 0 ≤ w x) (hnorm : ∑ x ∈ T, w x = 1)
    (hχ0 : ∀ x ∈ T, χ 0 x = 1)
    (hχneg : ∀ x ∈ T, χ (-β) x = star (χ β x))
    (hχnorm : ∀ x ∈ T, ‖χ β x‖ = 1)
    (horth : ∀ ν, (ν ∈ S ∨ ν = 0) → ∀ δ,
      (δ = 0 ∨ δ = β ∨ δ = -β) →
      avg T w (fun x => χ ν x*star (χ δ x)) = if ν = δ then 1 else 0)
    (hbound : ∀ x ∈ T, ‖1 + trig S b χ x‖^2 ≤ 1+η) :
    ‖b β + star (b (-β))‖ ≤ η := by
  let F := trig S b χ
  have hFβ : avg T w (fun x => F x*star (χ β x)) = b β :=
    extract_coefficient T w S b χ β hb
      (fun ν hν => horth ν (Or.inl hν) β (Or.inr (Or.inl rfl)))
  have hconjβ : avg T w (fun x => star (F x)*star (χ β x)) =
      star (b (-β)) :=
    extract_conjugate_coefficient T w S b χ β hb hχneg
      (fun ν hν => horth ν (Or.inl hν) (-β) (Or.inr (Or.inr rfl)))
  have hF0 : avg T w (fun x => F x*star (χ 0 x)) = b 0 :=
    extract_coefficient T w S b χ 0 hb
      (fun ν hν => horth ν (Or.inl hν) 0 (Or.inl rfl))
  have hmean : avg T w F = 0 := by
    calc
      _ = avg T w (fun x => F x*star (χ 0 x)) := by
        apply avg_congr
        intro x hx
        rw [hχ0 x hx, star_one, mul_one]
      _ = b 0 := hF0
      _ = 0 := hb 0 hS
  have hχzero : avg T w (fun x => star (χ β x)) = 0 := by
    calc
      _ = avg T w (fun x => χ 0 x*star (χ β x)) := by
        apply avg_congr
        intro x hx
        rw [hχ0 x hx, one_mul]
      _ = 0 := by
        rw [horth 0 (Or.inr rfl) β (Or.inr (Or.inl rfl)), if_neg (Ne.symm hβ)]
  have hcoef := twice_avg_deficit T w η F (fun x => star (χ β x))
  rw [hχzero, hFβ, hconjβ, mul_zero, zero_sub] at hcoef
  have hD : ∀ x ∈ T, 0 ≤ η/2-(F x).re :=
    fun x hx => deficit_nonneg (F x) η (hbound x hx)
  have hnormstar : ∀ x ∈ T, ‖star (χ β x)‖ = 1 := by
    intro x hx
    simpa only [Complex.star_def, Complex.norm_conj] using hχnorm x hx
  have hnormbound := deficit_avg_bound T w
    (fun x => η/2-(F x).re) (fun x => star (χ β x)) hw hD hnormstar
  rw [deficit_mass T w η F hnorm hmean] at hnormbound
  have hadd := congrArg norm hcoef
  rw [norm_mul, norm_neg] at hadd
  have htwo : ‖(2 : ℂ)‖ = 2 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs]; norm_num
  rw [htwo] at hadd
  linarith

end BHProgressions.ReflectionFourier

#print axioms BHProgressions.ReflectionFourier.avg_congr
#print axioms BHProgressions.ReflectionFourier.avg_mul_left
#print axioms BHProgressions.ReflectionFourier.avg_add
#print axioms BHProgressions.ReflectionFourier.avg_sub
#print axioms BHProgressions.ReflectionFourier.avg_sum
#print axioms BHProgressions.ReflectionFourier.avg_star
#print axioms BHProgressions.ReflectionFourier.avg_real
#print axioms BHProgressions.ReflectionFourier.avg_one
#print axioms BHProgressions.ReflectionFourier.extract_coefficient
#print axioms BHProgressions.ReflectionFourier.extract_conjugate_coefficient
#print axioms BHProgressions.ReflectionFourier.deficit_nonneg
#print axioms BHProgressions.ReflectionFourier.twice_avg_deficit
#print axioms BHProgressions.ReflectionFourier.deficit_avg_bound
#print axioms BHProgressions.ReflectionFourier.deficit_mass
#print axioms BHProgressions.ReflectionFourier.reflection_coefficient_bound

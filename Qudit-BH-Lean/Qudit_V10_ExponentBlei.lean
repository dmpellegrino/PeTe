import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
open scoped BigOperators
open Finset
noncomputable section
namespace QuditExponentBlei

theorem gm_holder {U I : Type*} [Fintype U] [Fintype I] [Nonempty U]
    (f : U → I → ℝ) (hf : ∀ u i, 0 ≤ f u i)
    (hF : ∀ u, 0 < ∑ i, f u i) :
    (∑ i, ∏ u, f u i ^ (1/(Fintype.card U : ℝ))) ≤
      ∏ u, (∑ i, f u i) ^ (1/(Fintype.card U : ℝ)) := by
  classical
  let t : ℝ := 1/(Fintype.card U : ℝ)
  let F : U → ℝ := fun u => ∑ i, f u i
  let g : U → I → ℝ := fun u i => f u i / F u
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : (∑ _ : U, t) = 1 := by
    simp only [sum_const, card_univ, nsmul_eq_mul, t]
    have h : (Fintype.card U : ℝ) ≠ 0 := by positivity
    field_simp
  have hg : ∀ u i, 0 ≤ g u i := fun u i => div_nonneg (hf u i) (hF u).le
  have hgs : ∀ u, (∑ i, g u i) = 1 := by
    intro u
    simp only [g, ← sum_div, F]
    exact div_self (hF u).ne'
  have ham : ∀ i, (∏ u, g u i ^ t) ≤ ∑ u, t * g u i := by
    intro i
    exact Real.geom_mean_le_arith_mean_weighted univ (fun _ => t) (fun u => g u i)
      (fun _ _ => ht.le) ht' (fun u _ => hg u i)
  have hbound : (∑ i, ∏ u, g u i ^ t) ≤ 1 := by
    calc
      _ ≤ ∑ i, ∑ u, t * g u i := sum_le_sum (fun i _ => ham i)
      _ = 1 := by
        rw [sum_comm]
        have he : ∀ u, (∑ i, t * g u i) = t := by
          intro u; rw [← mul_sum, hgs, mul_one]
        simp_rw [he]
        exact ht'
  have hfact : ∀ i, (∏ u, f u i ^ t) = (∏ u, F u ^ t) * ∏ u, g u i ^ t := by
    intro i
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro u hu
    rw [← Real.mul_rpow (hF u).le (hg u i)]
    congr 1
    dsimp [g]
    change f u i = F u * (f u i / F u)
    rw [mul_div_assoc', mul_comm (F u), mul_div_cancel_right₀ _ (hF u : 0 < F u).ne']
  change (∑ i, ∏ u, f u i ^ t) ≤ ∏ u, F u ^ t
  simp_rw [hfact, ← mul_sum]
  exact mul_le_of_le_one_right (prod_nonneg (fun u _ => Real.rpow_nonneg (hF u).le _)) hbound

variable {I ν : Type*} [Fintype I] [Fintype ν] [DecidableEq ν]
variable {d : ℕ}

def marginal (a : I → ℝ) (loc : I → Fin d → ν) (j : Fin d) (v : ν) : ℝ :=
  Real.sqrt (∑ i, if loc i j = v then a i ^ 2 else 0)

def mixed (a : I → ℝ) (loc : I → Fin d → ν) (j : Fin d) : ℝ :=
  ∑ v, marginal a loc j v

theorem marginal_nonneg (a : I → ℝ) (loc : I → Fin d → ν) (j : Fin d) (v : ν) :
    0 ≤ marginal a loc j v := Real.sqrt_nonneg _

theorem marginal_pos (a : I → ℝ) (loc : I → Fin d → ν) (i : I)
    (hi : 0 < a i) (j : Fin d) : 0 < marginal a loc j (loc i j) := by
  apply Real.sqrt_pos_of_pos
  have h : a i ^ 2 ≤ ∑ b, (if loc b j = loc i j then a b ^ 2 else 0) := by
    simpa only [if_pos rfl] using
      (single_le_sum (f := fun b => if loc b j = loc i j then a b ^ 2 else 0)
        (fun b _ => by dsimp; split <;> positivity) (mem_univ i))
  exact lt_of_lt_of_le (sq_pos_of_pos hi) h

theorem inverse_fibre_sum (a : I → ℝ) (loc : I → Fin d → ν) (j : Fin d) :
    (∑ i, a i^2 / marginal a loc j (loc i j)) = mixed a loc j := by
  classical
  calc
    _ = ∑ i, ∑ v : ν, if loc i j = v then a i^2 / marginal a loc j v else 0 := by
      apply sum_congr rfl
      intro i hi
      simp
    _ = ∑ v : ν, ∑ i, if loc i j = v then a i^2 / marginal a loc j v else 0 := sum_comm
    _ = _ := by
      unfold mixed
      apply sum_congr rfl
      intro v hv
      have hsum : (∑ i, if loc i j = v then a i^2 / marginal a loc j v else 0) =
          (∑ i, if loc i j = v then a i^2 else 0) / marginal a loc j v := by
        rw [sum_div]
        apply sum_congr rfl
        intro i hi
        split <;> simp_all
      rw [hsum]
      have hn : 0 ≤ ∑ i, (if loc i j = v then a i^2 else 0) :=
        sum_nonneg (fun i _ => by split <;> positivity)
      unfold marginal
      rw [← Real.sq_sqrt hn]
      by_cases hz : Real.sqrt (∑ i, if loc i j = v then a i^2 else 0) = 0
      · simp [hz]
      · field_simp

theorem prod_fibre_sum (a : I → ℝ) (loc : I → Fin d → ν) (hinj : Function.Injective loc) :
    (∑ i, ∏ j, marginal a loc j (loc i j)) ≤ ∏ j, mixed a loc j := by
  classical
  unfold mixed
  rw [Fintype.prod_sum]
  let f : (Fin d → ν) → ℝ := fun x => ∏ j, marginal a loc j (x j)
  change (∑ i, f (loc i)) ≤ ∑ x, f x
  rw [← sum_image (s := univ) (f := f) (fun a _ b _ h => hinj h)]
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro x hx hx'
  exact prod_nonneg (fun j _ => marginal_nonneg a loc j (x j))

def factors (a : I → ℝ) (loc : I → Fin d → ν) : Option (Fin d) → I → ℝ
  | none, i => ∏ j, marginal a loc j (loc i j)
  | some j, i => a i^2 / marginal a loc j (loc i j)

theorem factors_nonneg (a : I → ℝ) (loc : I → Fin d → ν) (u : Option (Fin d)) (i : I) :
    0 ≤ factors a loc u i := by
  cases u with
  | none => exact prod_nonneg (fun j _ => marginal_nonneg a loc j (loc i j))
  | some j => exact div_nonneg (sq_nonneg _) (marginal_nonneg a loc j (loc i j))

theorem product_factors (hd : 0 < d) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (loc : I → Fin d → ν) (i : I) :
    (∏ u, factors a loc u i) = a i ^ (2*d) := by
  classical
  rw [Fintype.prod_option]
  simp only [factors]
  by_cases hz : a i = 0
  · have hzero : (∏ j : Fin d, a i ^ 2 / marginal a loc j (loc i j)) = 0 := by
      apply prod_eq_zero (mem_univ (⟨0,hd⟩ : Fin d))
      simp [hz]
    rw [hzero, mul_zero, hz, zero_pow (by omega : 2*d ≠ 0)]
  · have hp : ∀ j, 0 < marginal a loc j (loc i j) :=
      marginal_pos a loc i (lt_of_le_of_ne (ha i) (Ne.symm hz))
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
    have hp' : (∏ j, marginal a loc j (loc i j)) ≠ 0 :=
      (prod_pos (fun j _ => hp j)).ne'
    field_simp

/-- Finite-support form of Blei's inequality before raising to 1/p. -/
theorem blei_power (hd : 0 < d) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (loc : I → Fin d → ν) (hinj : Function.Injective loc) :
    (∑ i, a i ^ (2*(d:ℝ)/((d:ℝ)+1))) ≤
      (∏ j, mixed a loc j) ^ (2/((d:ℝ)+1)) := by
  classical
  by_cases hz : ∀ i, a i = 0
  · have hp : 0 < 2*(d:ℝ)/((d:ℝ)+1) := by positivity
    simp_rw [hz, Real.zero_rpow hp.ne', sum_const_zero]
    exact Real.rpow_nonneg (prod_nonneg (fun j _ => sum_nonneg (fun v _ => marginal_nonneg a loc j v))) _
  · push_neg at hz
    obtain ⟨i, hi⟩ := hz
    have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
    have hp : ∀ j, 0 < marginal a loc j (loc i j) := marginal_pos a loc i hi'
    have hF : ∀ u, 0 < ∑ i, factors a loc u i := by
      intro u
      apply lt_of_lt_of_le _ (single_le_sum (fun i _ => factors_nonneg a loc u i) (mem_univ i))
      cases u with
      | none => exact prod_pos (fun j _ => hp j)
      | some j => exact div_pos (by positivity) (hp j)
    have H := gm_holder (factors a loc) (factors_nonneg a loc) hF
    rw [Fintype.card_option, Fintype.card_fin, Nat.cast_succ] at H
    have hprod : ∀ i, (∏ u : Option (Fin d), factors a loc u i ^ (1/((d:ℝ)+1))) =
        a i ^ (2*(d:ℝ)/((d:ℝ)+1)) := by
      intro i
      rw [Real.finset_prod_rpow _ _ (fun u _ => factors_nonneg a loc u i),
        product_factors hd a ha loc i, ← Real.rpow_natCast, ← Real.rpow_mul (ha i)]
      congr 1
      push_cast
      ring
    simp_rw [hprod] at H
    refine H.trans ?_
    rw [Fintype.prod_option]
    simp only [factors, inverse_fibre_sum]
    have hnonneg : ∀ j, 0 ≤ mixed a loc j := fun j => sum_nonneg (fun v _ => marginal_nonneg a loc j v)
    have hsum : 0 ≤ ∑ i, ∏ j, marginal a loc j (loc i j) :=
      sum_nonneg (fun i _ => prod_nonneg (fun j _ => marginal_nonneg a loc j (loc i j)))
    have hb := Real.rpow_le_rpow hsum (prod_fibre_sum a loc hinj) (by positivity : 0 ≤ 1/((d:ℝ)+1))
    rw [Real.finset_prod_rpow _ _ (fun j _ => hnonneg j)]
    calc
      _ ≤ (∏ j, mixed a loc j) ^ (1/((d:ℝ)+1)) *
          (∏ j, mixed a loc j) ^ (1/((d:ℝ)+1)) := by
        exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (prod_nonneg (fun j _ => hnonneg j)) _)
      _ = _ := by
        rw [← Real.rpow_add_of_nonneg (prod_nonneg (fun j _ => hnonneg j)) (by positivity) (by positivity)]
        congr 1
        ring

/-- Blei's inequality in the exact form used in Section 3. -/
theorem blei (hd : 0 < d) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (loc : I → Fin d → ν) (hinj : Function.Injective loc) :
    (∑ i, a i ^ (2*(d:ℝ)/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ))) ≤
      ∏ j, (mixed a loc j) ^ (1/(d:ℝ)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnonneg : ∀ j, 0 ≤ mixed a loc j := fun j => sum_nonneg (fun v _ => marginal_nonneg a loc j v)
  have hn : 0 ≤ ∑ i, a i ^ (2*(d:ℝ)/((d:ℝ)+1)) :=
    sum_nonneg (fun i _ => Real.rpow_nonneg (ha i) _)
  have hprod : 0 ≤ ∏ j, mixed a loc j := prod_nonneg (fun j _ => hnonneg j)
  calc
    _ ≤ ((∏ j, mixed a loc j) ^ (2/((d:ℝ)+1))) ^ (((d:ℝ)+1)/(2*(d:ℝ))) :=
      Real.rpow_le_rpow hn (blei_power hd a ha loc hinj) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul hprod, Real.finset_prod_rpow _ _ (fun j _ => hnonneg j)]
      congr 1
      field_simp

end QuditExponentBlei
#print axioms QuditExponentBlei.gm_holder
#print axioms QuditExponentBlei.blei_power
#print axioms QuditExponentBlei.blei

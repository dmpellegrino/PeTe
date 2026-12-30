import Main69
import BayartUpper69
import BayartLower69
noncomputable section
namespace Helson
open Real MvPolynomial MeasureTheory
variable {n m : ℕ} {r : ℝ}

def bayartRatios69 (m : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧ P ≠ 0 ∧
    x = √(haarMass64 2 P) / (haarMass64 r P)^(1/r)}

def B69 (m : ℕ) (r : ℝ) := sSup (bayartRatios69 m r)

theorem B_nn69 (m : ℕ) (r : ℝ) : 0 ≤ B69 m r := by
  apply Real.sSup_nonneg
  rintro _ ⟨n,_,P,_,_,rfl⟩
  exact div_nonneg (sqrt_nonneg _) (rpow_nonneg (mass_nn69 r P) _)

theorem B_ratio_upper69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    ∀ x ∈ bayartRatios69 m r, x ≤ √((2/r)^m) * scaleConstant68 / (m:ℝ)^((2/r-1)/4) := by
  rintro _ ⟨n,_,P,hP,_,rfl⟩
  have h := bayart_upper69 hr hu hm P hP
  rcases (rpow_nonneg (mass_nn69 r P) (1/r)).eq_or_lt with e|hp
  · rw [← e,div_zero]
    unfold scaleConstant68
    positivity
  rw [div_le_iff₀ hp,div_mul_eq_mul_div,mul_assoc]
  rwa [← mul_div_assoc] at h

theorem B_optimal69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) (hn : 0 < n)
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsHomogeneous m) :
    √(haarMass64 2 P) ≤ B69 m r * (haarMass64 r P)^(1/r) := by
  by_cases hz : P = 0
  · subst P
    have he : haarMass64 2 (0 : MvPolynomial (Fin n) ℂ) = 0 := by simp [parseval64]
    rw [he,Real.sqrt_zero]
    exact mul_nonneg (B_nn69 m r) (Real.rpow_nonneg (mass_nn69 _ _) _)
  rcases (rpow_nonneg (mass_nn69 r P) (1/r)).eq_or_lt with e|hp
  · have h := bayart_upper69 hr hu hm P hP
    rw [← e,mul_zero,zero_div,mul_zero] at h
    rwa [← e,mul_zero]
  exact (div_le_iff₀ hp).mp (le_csSup (s := bayartRatios69 m r)
    ⟨_,B_ratio_upper69 hm hr hu⟩ ⟨n,hn,P,hP,hz,rfl⟩)

theorem B_lower69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    √((2/r)^m) * exp (-5) / (m:ℝ)^((2/r-1)/4) ≤ B69 m r := by
  have hr0 := zero_lt_one.trans_le hr
  have ha := (one_le_div hr0).mpr hu
  have hb := div_le_self (by norm_num : (0:ℝ) ≤ 2) hr
  have h : (2/r)^m * (exp (-10) * (m:ℝ)^(-(2/r-1)/2)) ≤ (B69 m r)^2 := by
    apply bayart_lower69 hm ha hb (sq_nonneg _)
    intro n hn P hP
    rw [show 2/(2/r) = r by field_simp]
    have hi := B_optimal69 hm hr hu hn P hP
    have hsq (x : ℝ) : x ≤ (√x)^2 := by
      rcases le_total 0 x with e|e
      · exact (Real.sq_sqrt e).ge
      exact e.trans (sq_nonneg _)
    have hj := (hsq _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2)
    rw [mul_pow,← Real.rpow_mul_natCast (mass_nn69 r P),Nat.cast_ofNat,
      show 1/r*2 = 2/r by ring] at hj
    exact hj
  have he : (√((2/r)^m) * exp (-5) / (m:ℝ)^((2/r-1)/4))^2 =
      (2/r)^m * (exp (-10) * (m:ℝ)^(-(2/r-1)/2)) := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (2/r)^m),sq (exp _),← exp_add,← Real.rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ)),
      Nat.cast_ofNat,show -(2/r-1)/2 = -((2/r-1)/4*2) by ring,
      Real.rpow_neg (by positivity : 0 ≤ (m:ℝ)),div_eq_mul_inv]
    norm_num
    ring
  exact le_of_sq_le_sq (he.trans_le h) (B_nn69 m r)

theorem bayart69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    √((2/r)^m) * exp (-5) / (m:ℝ)^((2/r-1)/4) ≤ B69 m r ∧
    B69 m r ≤ √((2/r)^m) * scaleConstant68 / (m:ℝ)^((2/r-1)/4) :=
  ⟨B_lower69 hm hr hu,Real.sSup_le (B_ratio_upper69 hm hr hu)
    (by unfold scaleConstant68; positivity)⟩


#print axioms bayart69
end Helson

import Lower69
noncomputable section
namespace Helson
open Real MvPolynomial MeasureTheory
variable {n m : ℕ} {r : ℝ}

def ratios69 (m : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ n : ℕ, 0 < n ∧ ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m ∧ P ≠ 0 ∧
    x = √(∑ j ∈ P.support, coeffMass64 (2/r-1) P j) / (haarMass64 r P)^(1/r)}

def K69 (m : ℕ) (r : ℝ) := sSup (ratios69 m r)

theorem mass_nn69 (r : ℝ) (P : MvPolynomial (Fin n) ℂ) : 0 ≤ haarMass64 r P :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

theorem K_nn69 (m : ℕ) (r : ℝ) : 0 ≤ K69 m r := by
  apply Real.sSup_nonneg
  rintro _ ⟨n,_,P,_,_,rfl⟩
  exact div_nonneg (sqrt_nonneg _) (rpow_nonneg (mass_nn69 r P) _)

theorem ratio_upper69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    ∀ x ∈ ratios69 m r, x ≤ scaleConstant68 / (m:ℝ)^((2/r-1)/4) := by
  rintro _ ⟨n,_,P,hP,_,rfl⟩
  have h := scale_upper68 hr hu hm P hP
  rcases (rpow_nonneg (mass_nn69 r P) (1/r)).eq_or_lt with e|hp
  · rw [← e,div_zero]
    unfold scaleConstant68
    positivity
  rw [div_le_iff₀ hp,div_mul_eq_mul_div]
  exact h

theorem optimal69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) (hn : 0 < n)
    (P : MvPolynomial (Fin n) ℂ) (hP : P.IsHomogeneous m) :
    √(∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤ K69 m r * (haarMass64 r P)^(1/r) := by
  by_cases hz : P = 0
  · subst P
    simp only [support_zero,Finset.sum_empty,Real.sqrt_zero]
    exact mul_nonneg (K_nn69 m r) (Real.rpow_nonneg (mass_nn69 _ _) _)
  rcases (rpow_nonneg (mass_nn69 r P) (1/r)).eq_or_lt with e|hp
  · have h := scale_upper68 hr hu hm P hP
    rw [← e,mul_zero,zero_div] at h
    rwa [← e,mul_zero]
  exact (div_le_iff₀ hp).mp (le_csSup (s := ratios69 m r)
    ⟨_,ratio_upper69 hm hr hu⟩ ⟨n,hn,P,hP,hz,rfl⟩)

theorem K_lower69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    exp (-5) / (m:ℝ)^((2/r-1)/4) ≤ K69 m r := by
  have hr0 := zero_lt_one.trans_le hr
  have ha := (one_le_div hr0).mpr hu
  have hb := div_le_self (by norm_num : (0:ℝ) ≤ 2) hr
  have h : exp (-10) * (m:ℝ)^(-(2/r-1)/2) ≤ (K69 m r)^2 := by
    apply lower69 hm ha hb (sq_nonneg _)
    intro n hn P hP
    rw [show 2/(2/r) = r by field_simp]
    have hi := optimal69 hm hr hu hn P hP
    have hsq (x : ℝ) : x ≤ (√x)^2 := by
      rcases le_total 0 x with e|e
      · exact (Real.sq_sqrt e).ge
      exact e.trans (sq_nonneg _)
    have hj := (hsq _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2)
    rw [mul_pow,← Real.rpow_mul_natCast (mass_nn69 r P),Nat.cast_ofNat,
      show 1/r*2 = 2/r by ring] at hj
    exact hj
  have he : (exp (-5) / (m:ℝ)^((2/r-1)/4))^2 =
      exp (-10) * (m:ℝ)^(-(2/r-1)/2) := by
    rw [div_pow,sq (exp _),← exp_add,← Real.rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ)),
      Nat.cast_ofNat,show -(2/r-1)/2 = -((2/r-1)/4*2) by ring,
      Real.rpow_neg (by positivity : 0 ≤ (m:ℝ)),div_eq_mul_inv]
    norm_num
  exact le_of_sq_le_sq (he.trans_le h) (K_nn69 m r)

theorem kulikov69 (hm : 0 < m) (hr : 1 ≤ r) (hu : r ≤ 2) :
    exp (-5) / (m:ℝ)^((2/r-1)/4) ≤ K69 m r ∧
    K69 m r ≤ scaleConstant68 / (m:ℝ)^((2/r-1)/4) :=
  ⟨K_lower69 hm hr hu,Real.sSup_le (ratio_upper69 hm hr hu)
    (by unfold scaleConstant68; positivity)⟩

theorem helson69 (hm : 0 < m) :
    exp (-5) / (m:ℝ)^((1:ℝ)/4) ≤ K69 m 1 ∧
    K69 m 1 ≤ scaleConstant68 / (m:ℝ)^((1:ℝ)/4) := by
  simpa [show (2:ℝ)-1 = 1 by norm_num] using kulikov69 hm (r := 1) le_rfl (by norm_num)

theorem main69 : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ r : ℝ, 1 ≤ r → r ≤ 2 →
    c / (m:ℝ)^((2/r-1)/4) ≤ K69 m r ∧ K69 m r ≤ C / (m:ℝ)^((2/r-1)/4) :=
  ⟨exp (-5),scaleConstant68,exp_pos _,Real.sqrt_pos_of_pos (zero_lt_one.trans_le
    (le_max_left _ _)),fun _ hm _ hr hu => kulikov69 hm hr hu⟩
#print axioms kulikov69
#print axioms helson69
#print axioms main69
end Helson

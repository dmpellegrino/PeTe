import RosWeightedSectionUnion
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
/- Two absolute moment errors at the common scale imply a uniform comparison
with the maximum of their reference moments. -/
set_option maxHeartbeats 1600000 in
theorem section_norm_from_moments (r β : ℝ) (hr : 2 < r) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n S R P Q : ℝ, 0 < n → 0 ≤ S → R = max (n^(2/r)) S → 0 ≤ P → 0 ≤ Q →
      |P-β*n| ≤ δ*R^(r/2) → |Q-S| ≤ δ*R →
      let A := max ((β*n)^(1/r)) (Real.sqrt S)
      (3/4)*A ≤ max (P^(1/r)) (Real.sqrt Q) ∧ max (P^(1/r)) (Real.sqrt Q) ≤ (5/4)*A := by
  let b := min 1 β
  let d := min 1 (β^(2/r))
  have hb : 0 < b := lt_min (by norm_num) hβ
  have hd : 0 < d := lt_min (by norm_num) (Real.rpow_pos_of_pos hβ _)
  let δ := min b d / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro n S R P Q hn hS hR hP hQ hPerr hQerr
  let A := max ((β*n)^(1/r)) (Real.sqrt S)
  have hA : 0 < A := (Real.rpow_pos_of_pos (mul_pos hβ hn) _).trans_le (le_max_left _ _)
  have hR0 : 0 ≤ R := by rw [hR]; exact le_trans (Real.rpow_nonneg hn.le _) (le_max_left _ _)
  have hA2 : A^2 = max ((β*n)^(2/r)) S := by
    dsimp [A]
    rcases le_total ((β*n)^(1/r)) (Real.sqrt S) with h|h
    · rw [max_eq_right h,Real.sq_sqrt hS,max_eq_right]
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg hβ.le hn.le) _) h 2
      rw [← Real.rpow_two,← Real.rpow_mul (mul_nonneg hβ.le hn.le),show 1/r*2=2/r by ring,Real.sq_sqrt hS] at hh
      exact hh
    · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt hS,← Real.rpow_two,← Real.rpow_mul (mul_nonneg hβ.le hn.le),show 1/r*2=2/r by ring] at hh
      rw [max_eq_left h,max_eq_left hh,← Real.rpow_two,← Real.rpow_mul (mul_nonneg hβ.le hn.le),show 1/r*2=2/r by ring]
  have hAp : A^r = max (β*n) (S^(r/2)) := by
    dsimp [A]
    rw [Real.rpow_max (Real.rpow_nonneg (mul_nonneg hβ.le hn.le) _) (Real.sqrt_nonneg _) (by linarith)]
    rw [← Real.rpow_mul (mul_nonneg hβ.le hn.le),one_div_mul_cancel (by linarith : r ≠ 0),Real.rpow_one,
      Real.sqrt_eq_rpow,← Real.rpow_mul hS,show (1/2:ℝ)*r=r/2 by ring]
  have hR2 : d*R ≤ A^2 := by
    rw [hA2,hR,mul_max_of_nonneg _ _ hd.le]
    apply max_le
    · rw [Real.mul_rpow hβ.le hn.le]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn.le _)).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_left hS (min_le_left _ _)).trans (le_max_right _ _)
  have hRp : b*R^(r/2) ≤ A^r := by
    rw [hAp,hR,Real.rpow_max (Real.rpow_nonneg hn.le _) hS (by linarith),← Real.rpow_mul hn.le,
      show 2/r*(r/2)=1 by field_simp,Real.rpow_one,mul_max_of_nonneg _ _ hb.le]
    exact max_le ((mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le).trans (le_max_left _ _))
      ((mul_le_of_le_one_left (Real.rpow_nonneg hS _) (min_le_left _ _)).trans (le_max_right _ _))
  have hδb : δ ≤ b/4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδd : δ ≤ d/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hεP : δ*R^(r/2) ≤ A^r/4 := by nlinarith [mul_le_mul_of_nonneg_right hδb (Real.rpow_nonneg hR0 (r/2))]
  have hεQ : δ*R ≤ A^2/4 := by nlinarith [mul_le_mul_of_nonneg_right hδd hR0]
  have hloP : β*n-A^r/4 ≤ P := by have := (abs_le.mp hPerr).1; linarith
  have hupP : P ≤ β*n+A^r/4 := by have := (abs_le.mp hPerr).2; linarith
  have hloQ : S-A^2/4 ≤ Q := by have := (abs_le.mp hQerr).1; linarith
  have hupQ : Q ≤ S+A^2/4 := by have := (abs_le.mp hQerr).2; linarith
  have hr34 : (3/4:ℝ)^r ≤ 3/4 := by
    have hh := Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0 < (3/4:ℝ)) (by norm_num : (3/4:ℝ) ≤ 1) (by linarith : 1 ≤ r)
    simpa only [Real.rpow_one] using hh
  have hr54 : (5/4:ℝ) ≤ (5/4:ℝ)^r := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 5/4) (by linarith : 1 ≤ r)
    simpa only [Real.rpow_one] using hh
  have hPup : P^(1/r) ≤ (5/4)*A := by
    have hh : P ≤ ((5/4)*A)^r := by
      rw [Real.mul_rpow (by norm_num) hA.le]
      nlinarith [le_max_left (β*n) (S^(r/2)),mul_le_mul_of_nonneg_right hr54 (Real.rpow_nonneg hA.le r),hAp]
    have h := Real.rpow_le_rpow hP hh (by positivity : 0 ≤ 1/r)
    rwa [← Real.rpow_mul (by positivity),mul_one_div_cancel (by linarith : r ≠ 0),Real.rpow_one] at h
  have hQup : Real.sqrt Q ≤ (5/4)*A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [hA2,le_max_right ((β*n)^(2/r)) S,sq_nonneg A]
  refine ⟨?_,max_le hPup hQup⟩
  rcases le_total (β*n) (S^(r/2)) with h|h
  · have hs : (β*n)^(2/r) ≤ S := by
      have hh := Real.rpow_le_rpow (mul_nonneg hβ.le hn.le) h (by positivity : 0 ≤ 2/r)
      rwa [← Real.rpow_mul hS,show r/2*(2/r)=1 by field_simp,Real.rpow_one] at hh
    rw [max_eq_right hs] at hA2
    apply (le_max_right _ _).trans' 
    apply (Real.le_sqrt (by positivity) hQ).2
    nlinarith
  · have hpA : A^r = β*n := hAp.trans (max_eq_left h)
    have hh : ((3/4)*A)^r ≤ P := by
      rw [Real.mul_rpow (by norm_num) hA.le]
      nlinarith [mul_le_mul_of_nonneg_right hr34 (Real.rpow_nonneg hA.le r)]
    have hh' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ (3/4)*A) _) hh (by positivity : 0 ≤ 1/r)
    rw [← Real.rpow_mul (by positivity),mul_one_div_cancel (by linarith : r ≠ 0),Real.rpow_one] at hh'
    exact hh'.trans (le_max_left _ _)
#print axioms section_norm_from_moments
end
end RosWeighted

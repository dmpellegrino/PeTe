import FarmerJohnson.IntegralSigns

/-! Rademacher rounding with uniform clipping and controlled squared error. -/
open scoped BigOperators
namespace FarmerJohnson.GrothRound
open Rademacher IntegralSigns
noncomputable section
variable {n : ℕ}

def clip8 (x : ℝ) : ℝ := max (-8) (min 8 x)

theorem clip8_abs_le (x : ℝ) : |clip8 x| ≤ 8 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip8_abs_le_self (x : ℝ) : |clip8 x| ≤ |x| := by
  unfold clip8
  rcases le_total x (-8) with h|h
  · have hx : x ≤ 8 := by linarith
    rw [min_eq_right hx, max_eq_left h, abs_of_nonpos (by norm_num : (-8:ℝ)≤0), abs_of_nonpos (by linarith : x≤0)]
    linarith
  · rcases le_total x 8 with hx|hx
    · rw [min_eq_right hx,max_eq_right h]
    · rw [min_eq_left hx,max_eq_right (by norm_num : (-8:ℝ)≤8),abs_of_nonneg (by norm_num : (0:ℝ)≤8),abs_of_nonneg (by linarith : 0≤x)]
      exact hx

theorem clip8_error_sq (x : ℝ) : (x-clip8 x)^2 ≤ x^4/64 := by
  unfold clip8
  rcases le_total x (-8) with h|h
  · have hx : x ≤ 8 := by linarith
    rw [min_eq_right hx,max_eq_left h]
    have hsq : 64 ≤ x^2 := by nlinarith [sq_nonneg (x+8)]
    have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
    nlinarith
  · rcases le_total x 8 with hx|hx
    · rw [min_eq_right hx,max_eq_right h,sub_self]
      have hz : 0 ≤ x^4/64 := by positivity
      simpa using hz
    · rw [min_eq_left hx,max_eq_right (by norm_num : (-8:ℝ)≤8)]
      have hsq : 64 ≤ x^2 := by nlinarith [sq_nonneg (x-8)]
      have hh := mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
      nlinarith

def radVec (a : Fin n → ℝ) (r : Fin n → Bool) : ℝ :=
  signedSum a r / Real.sqrt ((2:ℝ)^n)

def clipVec (a : Fin n → ℝ) (r : Fin n → Bool) : ℝ :=
  clip8 (signedSum a r) / Real.sqrt ((2:ℝ)^n)

def errVec (a : Fin n → ℝ) (r : Fin n → Bool) : ℝ :=
  radVec a r - clipVec a r

theorem cube_second_exact (a : Fin n → ℝ) : cubeAverage a (fun x=>x^2) = ∑ i,a i^2 := by
  rw [← average_eq_cubeAverage]
  exact second_fin_eq a

theorem cube_fourth_le (a : Fin n → ℝ) : cubeAverage a (fun x=>x^4) ≤ 3*(∑ i,a i^2)^2 := by
  rw [← average_eq_cubeAverage]
  change fourth (List.ofFn a) ≤ _
  rw [← second_fin_eq]
  exact fourth_upper _

theorem radVec_sq (a : Fin n → ℝ) : ∑ r, (radVec a r)^2 = ∑ i,a i^2 := by
  unfold radVec
  simp_rw [div_pow]
  rw [← Finset.sum_div, Real.sq_sqrt (by positivity : 0≤(2:ℝ)^n)]
  simpa only [cubeAverage, div_eq_mul_inv, mul_comm] using cube_second_exact a

theorem radVec_sub (a b : Fin n → ℝ) (r : Fin n → Bool) :
    radVec (fun k=>a k-b k) r = radVec a r - radVec b r := by
  unfold radVec
  rw [← signedSum_sub,sub_div]

theorem radVec_pair (a b : Fin n → ℝ) :
    ∑ r, radVec a r * radVec b r = ∑ k,a k*b k := by
  have ha:=radVec_sq a
  have hb:=radVec_sq b
  have hd:=radVec_sq (fun k=>a k-b k)
  simp_rw [radVec_sub,sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hd
  linarith

theorem clipVec_abs_le (a : Fin n → ℝ) (r : Fin n → Bool) :
    |clipVec a r| ≤ 8 / Real.sqrt ((2:ℝ)^n) := by
  unfold clipVec
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (clip8_abs_le _) (Real.sqrt_nonneg _)

theorem clipVec_sq_le (a : Fin n → ℝ) : ∑ r, (clipVec a r)^2 ≤ ∑ i,a i^2 := by
  rw [← radVec_sq a]
  apply Finset.sum_le_sum
  intro r _
  apply sq_le_sq.mpr
  unfold clipVec radVec
  simp only [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (clip8_abs_le_self _) (Real.sqrt_nonneg _)

theorem errVec_sq_le (a : Fin n → ℝ) (ha : ∑ k,a k^2 ≤ 1) :
    ∑ r, (errVec a r)^2 ≤ 1/16 := by
  have hden : 0 < (2:ℝ)^n := by positivity
  have h_err (r : Fin n → Bool) : (errVec a r)^2 ≤ ((signedSum a r)^4/64) / (2:ℝ)^n := by
    unfold errVec radVec clipVec
    rw [← sub_div, div_pow, Real.sq_sqrt hden.le]
    exact div_le_div_of_nonneg_right (clip8_error_sq _) hden.le
  calc
    _ ≤ ∑ r : Fin n → Bool, ((signedSum a r)^4/64)/(2:ℝ)^n := Finset.sum_le_sum fun r _ => h_err r
    _ = cubeAverage a (fun x=>x^4)/64 := by
      unfold cubeAverage
      rw [← Finset.sum_div,← Finset.sum_div]
      ring
    _ ≤ 3*(∑ k,a k^2)^2/64 := by
      exact div_le_div_of_nonneg_right (cube_fourth_le a) (by norm_num)
    _ ≤ 1/16 := by
      have h : 0≤∑ k,a k^2 := by positivity
      have hsq : (∑ k,a k^2)^2 ≤ 1 := by nlinarith [mul_nonneg h (sub_nonneg.mpr ha)]
      linarith
end
end FarmerJohnson.GrothRound

#print axioms FarmerJohnson.GrothRound.clip8_abs_le
#print axioms FarmerJohnson.GrothRound.clip8_abs_le_self
#print axioms FarmerJohnson.GrothRound.clip8_error_sq
#print axioms FarmerJohnson.GrothRound.cube_second_exact
#print axioms FarmerJohnson.GrothRound.cube_fourth_le
#print axioms FarmerJohnson.GrothRound.radVec_sq
#print axioms FarmerJohnson.GrothRound.radVec_sub
#print axioms FarmerJohnson.GrothRound.radVec_pair
#print axioms FarmerJohnson.GrothRound.clipVec_abs_le
#print axioms FarmerJohnson.GrothRound.clipVec_sq_le
#print axioms FarmerJohnson.GrothRound.errVec_sq_le

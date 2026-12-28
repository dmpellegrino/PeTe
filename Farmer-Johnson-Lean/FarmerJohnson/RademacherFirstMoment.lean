import FarmerJohnson.RademacherMoments
import Mathlib.Data.Real.Sqrt

namespace FarmerJohnson.Rademacher
theorem average_cauchy_schwarz (l : List ℝ) (f g : ℝ → ℝ) :
    (average l (fun x => f x * g x))^2 ≤
      average l (fun x => (f x)^2) * average l (fun x => (g x)^2) := by
  let A := average l (fun x => (f x)^2)
  let B := average l (fun x => f x * g x)
  let C := average l (fun x => (g x)^2)
  have ha : 0 ≤ A := average_nonneg l _ (fun x => sq_nonneg _)
  have hquad (t : ℝ) : 0 ≤ t^2*A + (-2*t)*B + C := by
    have hh := average_nonneg l (fun x => (t*f x-g x)^2) (fun x => sq_nonneg _)
    have heq : (fun x => (t*f x-g x)^2) =
        (fun x => (t^2*(f x)^2 + (-2*t)*(f x*g x)) + (g x)^2) := by
      funext x; ring
    rw [heq, average_add, average_add, average_mul, average_mul] at hh
    exact hh
  change B^2 ≤ A*C
  by_cases hA : A = 0
  · have hB : B = 0 := by
      by_contra hB
      have h := hquad ((C+1)/(2*B))
      rw [hA, mul_zero, zero_add] at h
      have he : (-2*((C+1)/(2*B)))*B + C = -1 := by
        field_simp
        ring
      rw [he] at h
      linarith
    simp [hA, hB]
  · have hApos : 0 < A := lt_of_le_of_ne ha (Ne.symm hA)
    have h := hquad (B/A)
    have he : (B/A)^2*A + (-2*(B/A))*B + C = (A*C-B^2)/A := by
      field_simp
      ring
    rw [he] at h
    have hh := (le_div_iff₀ hApos).mp h
    linarith

noncomputable def first (l : List ℝ) : ℝ := average l abs
noncomputable def third (l : List ℝ) : ℝ := average l (fun x => |x|^3)

theorem first_nonneg (l : List ℝ) : 0 ≤ first l :=
  average_nonneg l _ abs_nonneg

theorem third_nonneg (l : List ℝ) : 0 ≤ third l :=
  average_nonneg l _ (fun x => by positivity)

theorem second_sq_le_first_third (l : List ℝ) :
    (second l)^2 ≤ first l * third l := by
  have h := average_cauchy_schwarz l (fun x => Real.sqrt |x|)
    (fun x => |x| * Real.sqrt |x|)
  have h1 : (fun x : ℝ => Real.sqrt |x| * (|x| * Real.sqrt |x|)) =
      (fun x => x^2) := by
    funext x
    calc
      _ = |x| * (Real.sqrt |x|)^2 := by ring
      _ = |x| * |x| := by rw [Real.sq_sqrt (abs_nonneg x)]
      _ = x^2 := by rw [← sq_abs x]; ring
  have h2 : (fun x : ℝ => (Real.sqrt |x|)^2) = abs := by
    funext x; exact Real.sq_sqrt (abs_nonneg x)
  have h3 : (fun x : ℝ => (|x| * Real.sqrt |x|)^2) = (fun x => |x|^3) := by
    funext x
    rw [mul_pow, Real.sq_sqrt (abs_nonneg x)]
    ring
  rw [h1,h2,h3] at h
  exact h

theorem third_sq_le_second_fourth (l : List ℝ) :
    (third l)^2 ≤ second l * fourth l := by
  have h := average_cauchy_schwarz l abs (fun x => x^2)
  have h1 : (fun x : ℝ => |x| * x^2) = (fun x => |x|^3) := by
    funext x
    rw [← sq_abs x]
    ring
  have h2 : (fun x : ℝ => |x|^2) = (fun x => x^2) := by
    funext x; exact sq_abs x
  have h3 : (fun x : ℝ => (x^2)^2) = (fun x => x^4) := by
    funext x; ring
  rw [h1,h2,h3] at h
  exact h

theorem first_sq_lower (l : List ℝ) :
    second l ≤ 3*(first l)^2 := by
  let A := first l
  let B := second l
  let C := third l
  let D := fourth l
  have ha : 0 ≤ A := first_nonneg l
  have hb : 0 ≤ B := second_nonneg l
  have hc : 0 ≤ C := third_nonneg l
  have h1 : B^2 ≤ A*C := second_sq_le_first_third l
  have h2 : C^2 ≤ B*D := third_sq_le_second_fourth l
  have h3 : D ≤ 3*B^2 := fourth_upper l
  change B ≤ 3*A^2
  by_cases hB : B = 0
  · rw [hB]; positivity
  have hbpos : 0 < B := lt_of_le_of_ne hb (Ne.symm hB)
  have h4 : B^4 ≤ A^2*C^2 := by
    calc
      B^4 = (B^2)^2 := by ring
      _ ≤ (A*C)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ A*C+B^2 by positivity)]
      _ = _ := by ring
  have h5 : A^2*C^2 ≤ A^2*(B*D) := mul_le_mul_of_nonneg_left h2 (sq_nonneg A)
  have h6 : A^2*(B*D) ≤ A^2*(B*(3*B^2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hb) (sq_nonneg A)
  have h7 : B^4 ≤ A^2*(B*(3*B^2)) := h4.trans (h5.trans h6)
  have h8 : B*B^3 ≤ (3*A^2)*B^3 := by nlinarith only [h7]
  exact le_of_mul_le_mul_right h8 (pow_pos hbpos 3)

theorem first_lower (l : List ℝ) :
    Real.sqrt (second l) / Real.sqrt 3 ≤ first l := by
  have h := first_sq_lower l
  have ha := first_nonneg l
  have hb := second_nonneg l
  have h3 : 0 < Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  apply (div_le_iff₀ h3).2
  have he : (first l * Real.sqrt 3)^2 = 3*(first l)^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  have hh : (Real.sqrt (second l))^2 ≤ (first l*Real.sqrt 3)^2 := by
    rwa [Real.sq_sqrt hb, he]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ha h3.le)).mp hh

theorem first_upper (l : List ℝ) : first l ≤ Real.sqrt (second l) := by
  have h := average_cauchy_schwarz l abs (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, average_const] at h
  change (first l)^2 ≤ second l at h
  exact (sq_le_sq₀ (first_nonneg l) (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt (second_nonneg l)])

end FarmerJohnson.Rademacher

#print axioms FarmerJohnson.Rademacher.average_cauchy_schwarz
#print axioms FarmerJohnson.Rademacher.first_nonneg
#print axioms FarmerJohnson.Rademacher.third_nonneg
#print axioms FarmerJohnson.Rademacher.second_sq_le_first_third
#print axioms FarmerJohnson.Rademacher.third_sq_le_second_fourth
#print axioms FarmerJohnson.Rademacher.first_sq_lower
#print axioms FarmerJohnson.Rademacher.first_lower

#print axioms FarmerJohnson.Rademacher.first_upper

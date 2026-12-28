import FarmerJohnson.DRFiniteNorming
import Mathlib.Analysis.MeanInequalities

/-! Weak moment estimates for a finite norming family extend to every
unit dual functional, losing only the square of the norming factor. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.DR

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {k m : ℕ}

theorem frame_of_norming_family (d : ℝ) (hd : 0 ≤ d) (w : Fin k → ℝ) (x : Fin k → X)
    (f : Fin m → X →L[ℝ] ℝ) (hnorm : ∀ z, ∃ j, ‖z‖ ≤ 2*|f j z|)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hstrong : d ≤ ∑ i, w i * ‖x i‖)
    (hpoint : ∀ j i, |f j (x i)| ≤ 2*d)
    (hsecond : ∀ j, ∑ i, w i * |f j (x i)|^2 ≤ 2*d) :
    Frame (X := X) d 8 := by
  refine ⟨k,w,x,hw,hw1,hstrong,?_⟩
  intro L hL
  constructor
  · intro i
    obtain ⟨j,hj⟩ := hnorm (x i)
    have h := (L.le_opNorm (x i)).trans (mul_le_of_le_one_left (norm_nonneg _) hL)
    rw [Real.norm_eq_abs] at h
    linarith [hpoint j i]
  · let z := ∑ i, (w i * L (x i)) • x i
    let S := ∑ i, w i * |L (x i)|^2
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    have hLz : L z = S := by
      simp only [z,S,map_sum,map_smul,smul_eq_mul,sq_abs]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hSz : S ≤ ‖z‖ := by
      calc
        S = ‖L z‖ := by rw [hLz,Real.norm_of_nonneg hS]
        _ ≤ ‖L‖ * ‖z‖ := L.le_opNorm _
        _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) hL
    obtain ⟨j,hj⟩ := hnorm z
    have hcs : (f j z)^2 ≤ S * (∑ i, w i * |f j (x i)|^2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => Real.sqrt (w i) * L (x i)) (fun i => Real.sqrt (w i) * f j (x i))
      have ha : (∑ i, (Real.sqrt (w i) * L (x i)) * (Real.sqrt (w i) * f j (x i))) = f j z := by
        simp only [z,map_sum,map_smul,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i hi
        calc
          _ = (Real.sqrt (w i))^2 * L (x i) * f j (x i) := by ring
          _ = _ := by rw [Real.sq_sqrt (hw i)]
      have hb : (∑ i, (Real.sqrt (w i) * L (x i))^2) = S := by
        unfold S
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow,Real.sq_sqrt (hw i),sq_abs]
      have hc : (∑ i, (Real.sqrt (w i) * f j (x i))^2) =
          ∑ i, w i * |f j (x i)|^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [mul_pow,Real.sq_sqrt (hw i),sq_abs]
      rwa [ha,hb,hc] at h
    have h1 : S ≤ 2 * |f j z| := hSz.trans hj
    have h2 : S^2 ≤ 4*(f j z)^2 := by
      calc
        _ ≤ (2*|f j z|)^2 := by gcongr
        _ = _ := by rw [mul_pow,sq_abs]; norm_num
    have H : S^2 ≤ 8*d*S := by
      have hh := mul_le_mul_of_nonneg_left (hsecond j) hS
      nlinarith
    change S ≤ 8*d
    by_cases hzero : S = 0
    · simp [hzero,hd]
    · have hp : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
      apply (mul_le_mul_right hp).mp
      nlinarith

#print axioms FarmerJohnson.DR.frame_of_norming_family
end FarmerJohnson.DR

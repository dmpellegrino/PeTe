import MazurInverseBound
import MazurHolder
noncomputable section
namespace Helson
open Real Metric Set
variable {κ R D : ℝ} {c z : ℂ} {f : ℂ → ℂ}

theorem bounded_schwarz (hd : DifferentiableOn ℂ f (ball c R))
    (hz : z ∈ ball c R) {B : ℝ} (hb : ∀ y ∈ ball c R, ‖f y-f c‖ ≤ B) :
    ‖f z-f c‖ ≤ B * (dist z c / R) := by
  have hr : 0 < R := nonempty_ball.mp ⟨z,hz⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm : MapsTo f (ball c R) (ball (f c) (B+ε)) := by
    intro y hy
    rw [mem_ball,dist_eq_norm]
    exact (hb y hy).trans_lt (lt_add_of_pos_right _ hε)
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hz
  rw [dist_eq_norm (f z),div_mul_eq_mul_div,mul_div_assoc] at hs
  have h1 : dist z c / R ≤ 1 := (div_le_one hr).mpr (mem_ball.mp hz).le
  linarith only [hs,mul_le_mul_of_nonneg_left h1 hε.le]

theorem mazur_schwarz (hk : 1 < κ) (hu : κ ≤ 2)
    (hd : DifferentiableOn ℂ f (ball c R)) (hz : z ∈ ball c R)
    (hb : ∀ y ∈ ball c R, ‖mazur κ (f y)-mazur κ (f c)‖ ≤ D) :
    ‖mazur κ (f z)-mazur κ (f c)‖^2 ≤ 256*D^2*(dist z c / R)^κ := by
  have hD := (norm_nonneg _).trans (hb z hz)
  have hr : 0 < R := nonempty_ball.mp ⟨z,hz⟩
  let q := dist z c / R
  have hq : 0 ≤ q := div_nonneg dist_nonneg hr.le
  have hq1 : q ≤ 1 := (div_le_one hr).mpr (mem_ball.mp hz).le
  have hk0 : 0 ≤ κ := by linarith
  have hbound (y) (hy : y ∈ ball c R) :
      ‖mazur κ (f y)‖ ≤ D + ‖mazur κ (f c)‖ :=
    by linarith [norm_sub_norm_le (mazur κ (f y)) (mazur κ (f c)), hb y hy]
  by_cases h : ‖mazur κ (f c)‖ ≤ D
  · let B := (2*D)^(2/κ:ℝ)
    have hB : B^κ = (2*D)^2 := by
      unfold B
      rw [← rpow_mul (by positivity),div_mul_cancel₀ _ (by linarith : κ ≠ 0),rpow_two]
    have hB0 : 0 ≤ B := by unfold B; positivity
    have hy' (y) (hy : y ∈ ball c R) : ‖f y‖ ≤ B := by
      apply le_of_not_gt; intro hlt
      have hh := rpow_lt_rpow hB0 hlt (show 0 < κ by linarith)
      rw [hB,← mazur_norm_sq hk] at hh
      exact (not_le.mpr hh) (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hbound y hy]) 2)
    have hs := bounded_schwarz hd hz (B := 2*B) (fun y hy =>
      (norm_sub_le _ _).trans (by linarith [hy' y hy,hy' c (mem_ball_self hr)]))
    refine (mazur_holder hk hu _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (norm_nonneg _) hs hk0) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [mul_rpow (by positivity) hq,mul_rpow (by norm_num) hB0,hB]
    have h2 : (2:ℝ)^κ ≤ 4 :=
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
        (by rw [rpow_two]; norm_num : (2:ℝ)^(2:ℝ) = 4)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hq _)
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg D),sq_nonneg D]
  · let A := ‖f c‖
    have ha : 0 < A := by
      unfold A
      apply lt_of_not_ge; intro h0
      have e := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
      simp [e,mazur,hD] at h
    have h4 : (4:ℝ) ≤ (4:ℝ)^κ := by
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hk.le
    have hy' (y) (hy : y ∈ ball c R) : ‖f y‖ ≤ 4*A := by
      apply le_of_not_gt; intro hlt
      have hh := rpow_lt_rpow (by positivity) hlt (show 0 < κ by linarith)
      rw [mul_rpow (by norm_num) ha.le,← mazur_norm_sq hk] at hh
      rw [← mazur_norm_sq hk (f y)] at hh
      have hl := pow_le_pow_left₀ (norm_nonneg _) (show ‖mazur κ (f y)‖ ≤
        2*‖mazur κ (f c)‖ by linarith [hbound y hy]) 2
      nlinarith only [hl,hh,mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖mazur κ (f c)‖)]
    let b := 1-κ/2
    have hb0 : 0 ≤ b := by unfold b; linarith
    have hs : ‖f z-f c‖ ≤ 8*A^b*D*q := by
      apply bounded_schwarz hd hz
      intro y hy
      refine (mazur_inverse_bound hk hu _ _).trans (mul_le_mul ?_ (hb y hy) (norm_nonneg _) (by positivity))
      have hm : max ‖f y‖ ‖f c‖ ≤ 4*A := max_le (hy' y hy) (by change A ≤ _; linarith)
      have ht := rpow_le_rpow (by positivity) hm hb0
      rw [mul_rpow (by norm_num) ha.le] at ht
      have hq4 : (4:ℝ)^b ≤ 4 := by
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (show b ≤ 1 by unfold b; linarith)
      change 2*(max ‖f y‖ ‖f c‖)^b ≤ _
      linarith only [ht,mul_le_mul_of_nonneg_right hq4 (rpow_nonneg ha.le b)]
    have ht := rpow_le_rpow_of_nonpos ha (le_max_right ‖f z‖ ‖f c‖) (sub_nonpos.mpr hu)
    refine (mazur_scaled hk hu _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4))
      (pow_le_pow_left₀ (norm_nonneg _) hs 2) (sq_nonneg _) (by positivity) |>.trans ?_)
    have he : A^(κ-2)*(A^b)^2 = 1 := by
      rw [← rpow_two,← rpow_mul ha.le,← rpow_add ha,show κ-2+b*2 = 0 by unfold b; ring,rpow_zero]
    have he' : q^2 ≤ q^κ := by
      rw [← rpow_two]
      rcases hq.eq_or_lt with e|e
      · rw [← e,zero_rpow (by norm_num : (2:ℝ) ≠ 0),zero_rpow (by linarith : κ ≠ 0)]
      exact rpow_le_rpow_of_exponent_ge e hq1 hu
    change _ ≤ 256*D^2*q^κ
    calc
      _ = 256*D^2*q^2*(A^(κ-2)*(A^b)^2) := by ring
      _ ≤ _ := by rw [he,mul_one]; exact mul_le_mul_of_nonneg_left he' (by positivity)

#print axioms mazur_schwarz
end Helson

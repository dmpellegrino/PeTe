import TorusC
import GridC
import MetricC

namespace TypicalBH
open Real Finset

theorem roundF {r : ℝ} (hr : 0 < r) : ∃ G : Finset Circle, G.card ≤ ⌈2*π/r⌉₊+1 ∧
    ∀ A B : ℂ, ∀ z : Circle, ∃ w ∈ G, (1-r^2)*‖A+B*(z:ℂ)‖ ≤ ‖A+B*(w:ℂ)‖ := by
  classical
  obtain ⟨G,hG,hg⟩ := gridC 1 hr
  let f (θ : BoxC 1) := Circle.exp (θ 0).val
  refine ⟨G.image f, card_image_le.trans (by simpa using hG), ?_⟩
  intro A B z
  let u := Circle.exp A.arg
  let v := Circle.exp B.arg
  obtain ⟨θ,hθ⟩ := angleBox (u/v)
  obtain ⟨φ,hφ,hp⟩ := hg (fun _ => θ)
  refine ⟨f φ,mem_image_of_mem _ hφ,?_⟩
  let t := (φ 0).val - θ.val
  have ht : |t| ≤ r := by unfold t; rw [abs_sub_comm]; exact hp 0
  have hc : 1-r^2 ≤ cos t := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    nlinarith [one_sub_sq_div_two_le_cos (x := t)]
  have hu : (‖A‖:ℂ) * (u:ℂ) = A := Complex.norm_mul_exp_arg_mul_I _
  have hv : (‖B‖:ℂ) * (v:ℂ) = B := Complex.norm_mul_exp_arg_mul_I _
  have hw : Circle.exp t * u = v * f φ := by
    unfold t f
    rw [Circle.exp_sub, hθ]
    rw [div_div_eq_mul_div, div_mul_cancel, mul_comm]
  have he : A + B * (f φ:ℂ) =
      ((‖A‖:ℂ) + (‖B‖:ℂ) * (Circle.exp t:ℂ)) * (u:ℂ) := by
    rw [add_mul, hu, mul_assoc, ← Circle.coe_mul, hw, Circle.coe_mul, ← mul_assoc, hv]
  rw [he, norm_mul, Circle.norm_coe, mul_one]
  by_cases h : 0 ≤ 1-r^2
  swap
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_le.mp h).le (norm_nonneg _)) (norm_nonneg _)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re]
  · have h1 := norm_add_le A (B*(z:ℂ))
    rw [norm_mul, Circle.norm_coe, mul_one] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 h, mul_le_mul_of_nonneg_left hc (norm_nonneg B),
      mul_nonneg (sq_nonneg r) (norm_nonneg A)]

#print axioms roundF
end TypicalBH

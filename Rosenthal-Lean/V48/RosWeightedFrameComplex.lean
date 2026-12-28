import RosWeightedFrameProbabilityReduction
open Finset
namespace RosWeighted
noncomputable section

def complexFrameMap {k L : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] (Fin L → ℝ)) :
    (Fin k → ℂ) →ₗ[ℂ] (Fin L → ℂ) where
  toFun u a := ∑ i, (J (Pi.single i 1) a : ℂ)*u i
  map_add' u v := by ext a; simp [mul_add,sum_add_distrib]
  map_smul' r u := by ext a; simp [mul_left_comm,Finset.mul_sum]

theorem frame_real_coordinate {k L : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (u : Fin k → ℝ) (a : Fin L) :
    J u a = ∑ i, J (Pi.single i 1) a*u i := by
  have hu : (∑ i, u i • (Pi.single i (1:ℝ) : Fin k → ℝ)) = u := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_lhs => rw [← hu]
  simp [map_sum, map_smul, Finset.sum_apply,mul_comm]

theorem complexFrame_re {k L : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (u : Fin k → ℂ) (a : Fin L) :
    (complexFrameMap J u a).re = J (fun i => (u i).re) a := by
  rw [frame_real_coordinate]
  change (∑ i, (J (Pi.single i 1) a : ℂ)*u i).re = _
  simp [Complex.re_sum,Complex.mul_re]

theorem complexFrame_im {k L : ℕ} (J : (Fin k → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (u : Fin k → ℂ) (a : Fin L) :
    (complexFrameMap J u a).im = J (fun i => (u i).im) a := by
  rw [frame_real_coordinate]
  change (∑ i, (J (Pi.single i 1) a : ℂ)*u i).im = _
  simp [Complex.im_sum,Complex.mul_im]

theorem complexFrame_norm_sq (z : ℂ) : ‖z‖^2 = ‖z.re‖^2 + ‖z.im‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem frame_complexification (p A C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (h : EuclideanFrame p ℝ A C) : EuclideanFrame p ℂ A (2^p*2*C) := by
  intro k hk
  obtain ⟨L,hL,hcost,J,hJ2,hJp⟩ := h k hk
  refine ⟨L,hL,hcost,complexFrameMap J,?_,?_⟩
  · intro u
    simp_rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,complexFrame_norm_sq,
      complexFrame_re,complexFrame_im,sum_add_distrib,add_div]
    have h1 := hJ2 (fun i => (u i).re)
    have h2 := hJ2 (fun i => (u i).im)
    simp only [Real.rpow_two] at h1 h2
    rw [h1,h2]
  · intro u
    have hpoint (z : ℂ) : ‖z‖^p ≤ (2:ℝ)^p*(‖z.re‖^p+‖z.im‖^p) := by
      have hh : ‖z‖ ≤ 2* max ‖z.re‖ ‖z.im‖ :=
        (Complex.norm_le_abs_re_add_abs_im z).trans (by
          rw [← Real.norm_eq_abs,← Real.norm_eq_abs]; linarith [le_max_left ‖z.re‖ ‖z.im‖,le_max_right ‖z.re‖ ‖z.im‖])
      refine (Real.rpow_le_rpow (norm_nonneg _) hh (by linarith)).trans ?_
      rw [Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left _ _))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖z.re‖ ‖z.im‖ with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    have hsum : (∑ a, ‖complexFrameMap J u a‖^p)/(L:ℝ) ≤
        (2:ℝ)^p*((∑ a, ‖J (fun i => (u i).re) a‖^p)/(L:ℝ) +
          (∑ a, ‖J (fun i => (u i).im) a‖^p)/(L:ℝ)) := by
      have hh := div_le_div_of_nonneg_right (sum_le_sum fun a (_ : a ∈ univ) => hpoint (complexFrameMap J u a)) (Nat.cast_nonneg L)
      simp only [complexFrame_re,complexFrame_im,← mul_sum,sum_add_distrib] at hh
      simpa [add_div,mul_div_assoc] using hh
    have hRe : (∑ i, ‖(u i).re‖^2)^(p/2) ≤ (∑ i, ‖u i‖^2)^(p/2) :=
      Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) (sum_le_sum fun i _ => by
        rw [complexFrame_norm_sq]; first | exact le_add_of_nonneg_right (sq_nonneg _) | exact le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
    have hIm : (∑ i, ‖(u i).im‖^2)^(p/2) ≤ (∑ i, ‖u i‖^2)^(p/2) :=
      Real.rpow_le_rpow (sum_nonneg fun _ _ => sq_nonneg _) (sum_le_sum fun i _ => by
        rw [complexFrame_norm_sq]; first | exact le_add_of_nonneg_right (sq_nonneg _) | exact le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
    refine hsum.trans ?_
    have h1 := (hJp (fun i => (u i).re)).trans (mul_le_mul_of_nonneg_left hRe hC)
    have h2 := (hJp (fun i => (u i).im)).trans (mul_le_mul_of_nonneg_left hIm hC)
    have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) p)
    convert hh using 1 <;> ring
#print axioms frame_complexification
end
end RosWeighted

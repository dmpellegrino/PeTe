import PoissonSubmean
import SpinBounds

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

theorem exists_radial_poly {n : ℕ} (s : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ y, eval y Q = radialEval P s y := by
  unfold radialEval
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨C a, fun _ => by simp⟩
  | add P R hP hR =>
    obtain ⟨Q,hQ⟩ := hP
    obtain ⟨S,hS⟩ := hR
    refine ⟨Q + S, fun y => ?_⟩
    rw [map_add, hQ, hS, map_add]
  | mul_X P i hP =>
    obtain ⟨Q,hQ⟩ := hP
    refine ⟨Q * (C (Real.exp (-s) : ℂ) * X i), fun y => ?_⟩
    rw [map_mul, hQ, map_mul, eval_X, eval_C, map_mul, eval_X]

theorem spin_average {n : ℕ} {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (F : (Fin n → ℂ) → ℝ) (cF : Continuous F) :
    Integrable (fun y => ∫ t, F (spin t y) ∂angleLaw n s) (bergmanLaw n p) ∧
    (∫ y, ∫ t, F (spin t y) ∂angleLaw n s ∂bergmanLaw n p) =
      ∫ y, F y ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  obtain ⟨M,bM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).bddAbove_image cF.norm.continuousOn
  have hi : Integrable (Function.uncurry fun y t => F (spin t y))
      ((bergmanLaw n p).prod (angleLaw n s)) := by
    refine (integrable_const M).mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      apply cF.measurable.comp
      unfold spin
      fun_prop
    · have ha : ∀ᵐ x ∂(bergmanLaw n p).prod (angleLaw n s), ∀ j, ‖x.1 j‖ < 1 :=
        Measure.quasiMeasurePreserving_fst.ae (interior_ae n hp)
      filter_upwards [ha] with x hx
      apply bM
      refine ⟨spin x.2 x.1, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (spin_norm_le _ _).trans
        ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (hx j).le)
  refine ⟨hi.integral_prod_left, ?_⟩
  have he (t : Fin n → ℝ) :
      (∫ y, F (spin t y) ∂bergmanLaw n p) = ∫ y, F y ∂bergmanLaw n p := by
    have ht := spin_bergman hp t
    have h := integral_map ht.measurable.aemeasurable
      (cF.aestronglyMeasurable (μ := Measure.map (spin t) (bergmanLaw n p)))
    rw [ht.map_eq] at h
    exact h.symm
  rw [integral_integral_swap hi]
  simp [he]

theorem half_decay {n : ℕ} {p s κ : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    (∫ y, ‖radialEval P (s+s) y‖^κ ∂bergmanLaw n p) ≤
      ∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p := by
  obtain ⟨Q,hQ⟩ := exists_radial_poly s P
  have he (y : Fin n → ℂ) : radialEval Q s y = radialEval P (s+s) y := by
    rw [radialEval, hQ]
    simp only [radialEval, neg_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  have h := spin_average hp hs _ (polynomial_cont hk Q)
  have hi := integral_mono (radial_integrable hp hk Q s) h.1
    (poisson_submean hs (by linarith : 0 < κ) Q)
  have hfinal := hi.trans_eq h.2
  simp only [he, polynomialDensity, hQ] at hfinal
  exact hfinal

#print axioms exists_radial_poly
#print axioms spin_average
#print axioms half_decay
end Helson

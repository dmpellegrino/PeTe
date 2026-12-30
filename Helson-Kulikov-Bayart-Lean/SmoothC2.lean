import SmoothIntegral

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

theorem smooth_poly_eval {n : ℕ} (P : MvPolynomial (Fin n) ℂ) (k : ℕ) :
    ContDiff ℝ k (fun y => eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact contDiff_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, eval_X]
    exact hP.mul (contDiff_apply ℝ ℂ i)

theorem smooth_update {n : ℕ} (j : Fin n) (k : ℕ) :
    ContDiff ℝ k (fun a : ℂ × (Fin n → ℂ) => Function.update a.2 j a.1) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = j
  · subst i
    simp only [Function.update_self]
    exact contDiff_fst
  simp only [Function.update_of_ne hi]
  exact (contDiff_apply ℝ ℂ i).comp contDiff_snd

theorem smooth_all_orders {n : ℕ} {p κ ρ : ℝ} (hp : 1 < p) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (k : ℕ) :
    ContDiff ℝ k (smoothMarginal p κ ρ P j) := by
  let f := fun a : ℂ × (Fin n → ℂ) => eval (Function.update a.2 j a.1) P
  have hf : ContDiff ℝ k f := (smooth_poly_eval P k).comp (smooth_update j k)
  exact integral_contDiff hp k (F := fun a => (‖f a‖^2 + ρ)^(κ/2))
    (((hf.norm_sq ℂ).add contDiff_const).rpow_const_of_ne (fun a => by positivity))

theorem smooth_C2 {n : ℕ} {p κ ρ : ℝ} (hp : 1 < p) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    ContDiff ℝ 2 (smoothMarginal p κ ρ P j) := by
  simpa only [Nat.cast_ofNat] using smooth_all_orders (κ := κ) hp hr P j 2

#print axioms smooth_poly_eval
#print axioms smooth_update
#print axioms smooth_all_orders
#print axioms smooth_C2
end Helson

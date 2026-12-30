import PolynomialData
import IntegralSupport

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ}

def smoothMarginal (p κ ρ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :=
  ∫ y, (‖eval (Function.update y j z) P‖^2 + ρ)^(κ/2) ∂bergmanLaw n p

theorem smooth_cont {p κ ρ : ℝ} (hp : 1 < p) (hk : 1 < κ) (_hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) : Continuous (smoothMarginal p κ ρ P j) :=
  slice_continuous hp (fun y => (‖eval y P‖^2 + ρ)^(κ/2))
    (((P.continuous_eval.norm.pow 2).add continuous_const).rpow_const
      fun _ => Or.inr (by linarith)) j

theorem smooth_scalar {κ a : ℝ} (hk : 1 < κ) (hu : κ ≤ 2) (ha : 0 < a) (ha' : a ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) :
    x^κ ≤ (x^2+a^2)^(κ/2) ∧ (x^2+a^2)^(κ/2) ≤ x^κ + a := by
  have he {u : ℝ} (h : 0 ≤ u) : (u^2)^(κ/2) = u^κ := by
    rw [← Real.rpow_natCast_mul h]
    norm_num
    rw [show 2 * (κ/2) = κ by ring]
  have h0 : 0 ≤ κ/2 := by linarith
  constructor
  · exact (he hx).symm.le.trans
      (Real.rpow_le_rpow (sq_nonneg x) (le_add_of_nonneg_right (sq_nonneg a)) h0)
  · apply (Real.rpow_add_le_add_rpow (sq_nonneg x) (sq_nonneg a) h0 (by linarith)).trans
    rw [he hx, he ha.le]
    exact add_le_add le_rfl (Real.rpow_le_self_of_le_one ha.le ha' hk.le)

theorem smooth_sandwich {p κ a : ℝ} (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (ha : 0 < a) (ha' : a ≤ 1) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :
    polynomialMarginal p κ P j z ≤ smoothMarginal p κ (a^2) P j z ∧
    smoothMarginal p κ (a^2) P j z ≤ polynomialMarginal p κ P j z + a := by
  letI := bergman_law_probability n hp
  let f := fun y : Fin n → ℂ => ‖eval (Function.update y j z) P‖
  have cf : Continuous f :=
    (P.continuous_eval.comp (continuous_id.update j continuous_const)).norm
  have h1 : Integrable (fun y => f y ^ κ) (bergmanLaw n p) :=
    joint_cont_integrable hp (cf.rpow_const (fun _ => Or.inr (by linarith)))
  have h2 : Integrable (fun y => (f y ^ 2 + a^2)^(κ/2)) (bergmanLaw n p) :=
    joint_cont_integrable hp (((cf.pow 2).add continuous_const).rpow_const
      fun _ => Or.inr (by linarith))
  have he (y : Fin n → ℂ) := smooth_scalar hk hu ha ha' (f y) (norm_nonneg _)
  refine ⟨integral_mono h1 h2 (fun y => (he y).1), ?_⟩
  have h := integral_mono h2 (h1.add (integrable_const a)) (fun y => (he y).2)
  simp only [Pi.add_apply] at h
  rw [integral_add h1 (integrable_const a), integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
  exact h

#print axioms smooth_cont
#print axioms smooth_scalar
#print axioms smooth_sandwich
end Helson

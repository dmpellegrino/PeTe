import CoordC
import MomentC

namespace TypicalBH
open Radial MeasureTheory ProbabilityTheory Real Finset
noncomputable section
variable {n : ℕ}
def sumC (Λ : Finset (Fin n → ℕ)) (m : ℕ) (a : Coeff Λ) :=
  ∑ i : ↥Λ, ‖a i‖ ^ qC m

theorem momentSumC (Λ : Finset (Fin n → ℕ)) (m : ℕ) (t : ℝ) :
    (∫ a, exp (t * sumC Λ m a) ∂gaussian (Coeff Λ)) = (mgC m t)^Λ.card := by
  let f := fun (i : ↥Λ) (a : Coeff Λ) => exp (t * ‖a i‖ ^ qC m)
  have hm (i : ↥Λ) : Measurable (fun a : Coeff Λ => a i) :=
    (measurable_pi_apply i).comp measurable_coeffs
  have hg : Measurable (fun z : ℂ => exp (t * ‖z‖ ^ qC m)) := by fun_prop
  have hf (i : ↥Λ) : Measurable (f i) := hg.comp (hm i)
  have hi : iIndepFun f (gaussian (Coeff Λ)) :=
    (coordIndep Λ).comp (fun _ z => exp (t * ‖z‖ ^ qC m)) (fun _ => hg)
  have he (i : ↥Λ) : (∫ a, f i a ∂gaussian (Coeff Λ)) = mgC m t := by
    unfold mgC
    rw [← coordLaw Λ i, integral_map (hm i).aemeasurable hg.aestronglyMeasurable]
  simp only [sumC, Finset.mul_sum, Real.exp_sum]
  rw [indepProdMoment f hf hi]
  simp only [he, prod_const, card_univ, Fintype.card_coe]

theorem tiltC (Λ : Finset (Fin n → ℕ)) (m : ℕ) (t c : ℝ) (hp : 0 < mgC m t) :
    (gaussian (Coeff Λ)).real {a | t * (c * Λ.card) ≤ t * sumC Λ m a} ≤
      (mgC m t / exp (t*c))^Λ.card := by
  have hm := momentSumC Λ m t
  have hint : Integrable (fun a => exp (t * sumC Λ m a)) (gaussian (Coeff Λ)) := by
    by_contra h
    exact (ne_of_gt (pow_pos hp Λ.card)) ((integral_undef h).symm.trans hm).symm
  have hb := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => (exp_pos _).le)) hint (exp (t*(c*Λ.card)))
  rw [hm] at hb
  simp only [exp_le_exp] at hb
  rw [div_pow, ← Real.exp_nat_mul, le_div_iff₀ (exp_pos _),
    mul_comm, show (Λ.card:ℝ)*(t*c) = t*(c*Λ.card) by ring]
  exact hb

#print axioms momentSumC
#print axioms tiltC
end
end TypicalBH


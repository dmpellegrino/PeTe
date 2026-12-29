import JoinLaw
import Mathlib.MeasureTheory.Integral.Pi

namespace TypicalBH.Radial
open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ} (Λ : Finset (Fin n → ℕ))
set_option backward.isDefEq.respectTransparency false

theorem coeffProduct : (gaussian (Coeff Λ)).map coeffs =
    Measure.pi (fun _ : ↥Λ => Small.complexGaussian) := by
  let f : (↥Λ → ℂ) → Coeff Λ := (EuclideanSpace.equiv ↥Λ ℂ).symm
  have hf : Measurable f := (EuclideanSpace.equiv ↥Λ ℂ).symm.continuous.measurable
  let ν := Measure.pi (fun _ : ↥Λ => gaussian ℂ)
  have h : ν.map f = gaussian (Coeff Λ) := by
    apply Measure.ext_of_charFun
    funext t
    rw [gaussCF, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
    have he (x : ↥Λ → ℂ) : ⟪f x,t⟫ = ∑ i, ⟪x i,t i⟫ := by rw [PiLp.inner_apply]; rfl
    simp only [he, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [integral_fintype_prod_eq_prod (E := fun _ : ↥Λ => ℂ)
      (fun i x => Complex.exp (↑⟪x,t i⟫ * I))]
    simp only [← charFun_apply, gaussCF, ← Complex.exp_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, ← ofReal_pow, ← ofReal_sum, PiLp.norm_sq_eq_of_L2]
  rw [planeGaussian, ← h, Measure.map_map measurable_coeffs hf]
  exact Measure.map_id

theorem coordLaw (i : ↥Λ) :
    (gaussian (Coeff Λ)).map (fun a => a i) = Small.complexGaussian := by
  have h := (measurePreserving_eval (fun _ : ↥Λ => Small.complexGaussian) i).map_eq
  rw [← coeffProduct Λ, Measure.map_map (measurable_pi_apply i) measurable_coeffs] at h
  exact h

theorem coordIndep : iIndepFun (fun i : ↥Λ => fun a : Coeff Λ => a i) (gaussian (Coeff Λ)) := by
  have hm (i : ↥Λ) : AEMeasurable (fun a : Coeff Λ => a i) (gaussian (Coeff Λ)) :=
    ((measurable_pi_apply i).comp measurable_coeffs).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  simp only [coordLaw]
  exact coeffProduct Λ

#print axioms coeffProduct
#print axioms coordLaw
#print axioms coordIndep
end
end TypicalBH.Radial


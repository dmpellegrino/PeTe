import IsometryC
namespace TypicalBH
open Radial MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {n : ℕ} (Λ : Finset (Fin n → ℕ))

theorem unitLawC (b : ↥Λ → ℂ) (hb : ∑ i, ‖b i‖^2 = 1) :
    (gaussian (Coeff Λ)).map (fun a => ∑ i, a i * b i) = Small.complexGaussian := by
  let u : Coeff Λ := WithLp.toLp 2 (fun i => conj (b i))
  have hu : ‖u‖ = 1 := by
    have h : ‖u‖^2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simpa [u] using hb
    nlinarith [norm_nonneg u]
  have he (a : Coeff Λ) : ⟪u,a⟫_ℂ = ∑ i, a i * b i := by
    rw [PiLp.inner_apply]
    simp [u, RCLike.inner_apply]
  have hf : Measurable (fun a : Coeff Λ => ∑ i, a i * b i) := by
    simp_rw [← he]
    exact (innerSL ℂ u).continuous.measurable
  have hri (x y : Coeff Λ) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => real_inner_eq_re_inner ℂ (x i) (y i))
  have hi (a : Coeff Λ) (t : ℂ) : ⟪∑ i, a i * b i,t⟫_ℝ = ⟪a,t • u⟫_ℝ := by
    rw [← he, real_inner_eq_re_inner ℂ, hri a,
      inner_smul_right, RCLike.inner_apply, inner_conj_symm]
    rfl
  rw [planeGaussian]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  simp_rw [hi]
  rw [← charFun_apply, gaussCF, gaussCF, norm_smul, hu, mul_one]

#print axioms unitLawC
end
end TypicalBH


import CoordC
namespace TypicalBH
open Radial ProbabilityTheory MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {n : ℕ} (Λ : Finset (Fin n → ℕ)) (b : ↥Λ → ℂ)
private def vecC : Coeff Λ := WithLp.toLp 2 (fun i => conj (b i))
private lemma vecC_inner (a : Coeff Λ) :
    ⟪vecC Λ b,a⟫_ℂ = ∑ i : ↥Λ, a i * b i := by
  rw [PiLp.inner_apply]
  simp [vecC, RCLike.inner_apply]

theorem linearMemC :
    MemLp (fun a : Coeff Λ => ∑ i : ↥Λ, a i * b i) 2 (gaussian (Coeff Λ)) := by
  simp_rw [← vecC_inner]
  exact (gaussianId.map ((innerSL ℂ (vecC Λ b)).restrictScalars ℝ)).memLp_two

theorem linearIsoC :
    (∫ a : Coeff Λ, ‖∑ i : ↥Λ, a i * b i‖^2 ∂gaussian (Coeff Λ)) = ∑ i, ‖b i‖^2 := by
  let u := vecC Λ b
  let v := Complex.I • u
  have hri (x y : Coeff Λ) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_congr rfl (fun i _ => real_inner_eq_re_inner ℂ (x i) (y i))
  have h (a : Coeff Λ) : ‖∑ i : ↥Λ, a i * b i‖^2 =
      ⟪u,a⟫_ℝ * ⟪u,a⟫_ℝ + ⟪v,a⟫_ℝ * ⟪v,a⟫_ℝ := by
    rw [← vecC_inner, hri, hri v, Complex.sq_norm, Complex.normSq_apply]
    simp [v, inner_smul_left, u]
  have hi (w : Coeff Λ) : MemLp (fun a => ⟪w,a⟫_ℝ) 2 (gaussian (Coeff Λ)) :=
    (gaussianId.map (innerSL ℝ w)).memLp_two
  simp_rw [h]
  have hj (w : Coeff Λ) : Integrable (fun a => ⟪w,a⟫_ℝ * ⟪w,a⟫_ℝ) (gaussian (Coeff Λ)) :=
    (hi w).integrable_mul (hi w)
  rw [integral_add (hj u) (hj v),
    gaussianCross, gaussianCross, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hv : ‖v‖ = ‖u‖ := by simp [v, norm_smul]
  have hu : ‖u‖^2 = ∑ i, ‖b i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u,vecC]
  rw [hv, hu]
  ring
#print axioms linearMemC
#print axioms linearIsoC
end
end TypicalBH


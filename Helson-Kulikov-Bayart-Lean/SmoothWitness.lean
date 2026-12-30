import SmoothPair
import AnalyticIntegral

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped ComplexConjugate

/-- A holomorphic supporting function for the regularized marginal, with equality at x. -/
theorem smooth_witness {n : ℕ} {p κ ρ : ℝ} (hp : 1 < p) (hk : 1 < κ) (hr : 0 < ρ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (x : ℂ) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ H x = (smoothMarginal p κ ρ P j x : ℂ) ∧
    ∀ z, ‖H z‖^κ ≤ (smoothMarginal p κ ρ P j x)^(κ-1) * smoothMarginal p κ ρ P j z := by
  let A := fun (z : ℂ) (y : Fin n → ℂ) => eval (Function.update y j z) P
  let H := fun z => ∫ y, smoothPair κ ρ (A x y) (A z y) ∂bergmanLaw n p
  have ca (z) : Continuous (A z) :=
    P.continuous_eval.comp (continuous_id.update j continuous_const)
  refine ⟨H, ?_, ?_, fun z => smoothPair_integral hp hk hr (A x) (A z) (ca x) (ca z)⟩
  · let d := fun y => (((‖A x y‖^2+ρ)^((κ-2)/2) : ℝ) : ℂ)
    let c := fun y => d y * conj (A x y)
    have cd : Continuous d := Complex.continuous_ofReal.comp
      ((((ca x).norm.pow 2).add continuous_const).rpow_const
        (fun y => Or.inl (by dsimp; positivity)))
    have cc : Continuous c := cd.mul (Complex.continuous_conj.comp (ca x))
    obtain ⟨B,bc⟩ := joint_bdd hp cc.norm
    have he : H = fun z => (∫ y, c y * A z y ∂bergmanLaw n p) +
        ∫ y, d y * (ρ:ℂ) ∂bergmanLaw n p := by
      funext z
      have h (y) : smoothPair κ ρ (A x y) (A z y) = c y * A z y + d y * (ρ:ℂ) := by
        unfold c d smoothPair
        rw [mul_add, ← mul_assoc]
      unfold H
      simp_rw [h]
      exact integral_add (joint_cont_integrable hp (cc.mul (ca z)))
        (joint_cont_integrable hp (cd.mul continuous_const))
    rw [he]
    exact (weighted_eval_diff hp P j c cc.measurable bc).add (differentiable_const _)
  · unfold H
    simp_rw [smoothPair_self κ hr, integral_complex_ofReal]
    rfl

#print axioms smooth_witness
end Helson

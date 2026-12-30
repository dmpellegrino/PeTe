import IntegralSupport
import AnalyticIntegral
import SquareSlice

noncomputable section
namespace Helson
open MeasureTheory

variable {p κ : ℝ} {n : ℕ} {w : ℂ}

theorem marginal_supports (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (hw : ‖w‖ < 1) :
    DiskSupports (recentered p (polynomialMarginal p κ P j) w) := by
  let F := analyticSlice p κ P j w
  let f := recentered p (polynomialMarginal p κ P j) w
  have cf (x : ℂ) (_hx : ‖x‖ ≤ 1) : Continuous (F x) := by
    have he : Continuous (fun y : Fin n → ℂ => Function.update y j (phi w x)) :=
      (continuous_update j).comp (continuous_id.prodMk continuous_const)
    unfold F analyticSlice
    exact continuous_const.mul (P.continuous_eval.comp he)
  have val (x : ℂ) (hx : ‖x‖ ≤ 1) : (∫ y, ‖F x y‖^κ ∂bergmanLaw n p) = f x := by
    simp only [F, analyticSlice_power hp hk P j hw x hx, sliceWeight, square_slice p κ P j hw]
    rfl
  intro z hz
  let c := fun y => powerDual κ (F z y)
  let L := fun x => ∫ y, c y * F x y ∂bergmanLaw n p
  obtain ⟨mc, B, bc⟩ := dual_bdd hp hk (cf z hz)
  have dl : DifferentiableOn ℂ L (Metric.closedBall 0 1) :=
    analyticSlice_integral hp hk P j hw c mc bc
  let A := fun x => (κ:ℂ) * L x + (((1-κ)*f z : ℝ) : ℂ)
  have ha (x : ℂ) : (A x).re = κ * (L x).re + (1-κ) * f z := by
    simp [A, Complex.mul_re]
  refine ⟨A, ((differentiableOn_const _).mul dl).add (differentiableOn_const _), ?_, ?_⟩
  · have he : (L z).re = f z := by
      have h := integral_re (dual_eval_integrable hp hk (cf z hz) (cf z hz))
      change (∫ y, (powerDual κ (F z y) * F z y).re ∂bergmanLaw n p) = (L z).re at h
      simp only [powerDual_self hk, val z hz] at h
      exact h.symm
    rw [ha, he]
    change _ = f z
    ring
  · intro x hx
    have h := integral_support hp hk (cf z hz) (cf x hx)
    rw [val z hz, val x hx] at h
    rw [ha]
    exact h

#print axioms marginal_supports
end Helson

import Transport
noncomputable section
namespace Helson
open MeasureTheory Real
variable {p κ : ℝ} {n : ℕ} {w : ℂ}

theorem slice_support (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (P : MvPolynomial (Fin n) ℂ)
    (j : Fin n) (hw : ‖w‖ < 1) :
    let f := recentered p (polynomialMarginal p κ P j) w
    ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (Metric.closedBall 0 1) ∧
      (A 0).re = f 0 ∧ (∀ x, ‖x‖ ≤ 1 → (A x).re ≤ f x ∧
        (A x).re ≤ κ*((f 0)^(1-1/κ)*(f x)^(1/κ))+(1-κ)*f 0) ∧
      ∀ x, ‖x‖ ≤ 1 → (κ-1)*sliceSquare p κ P j w x ≤ 2*(f x - (A x).re) := by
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
  intro _
  let z : ℂ := 0
  have hz : ‖z‖ ≤ 1 := by simp [z]
  let c := fun y => powerDual κ (F z y)
  let L := fun x => ∫ y, c y * F x y ∂bergmanLaw n p
  obtain ⟨mc, B, bc⟩ := dual_bdd hp hk (cf z hz)
  have dl : DifferentiableOn ℂ L (Metric.closedBall 0 1) :=
    analyticSlice_integral hp hk P j hw c mc bc
  let A := fun x => (κ:ℂ) * L x + (((1-κ)*f z : ℝ) : ℂ)
  have ha (x : ℂ) : (A x).re = κ * (L x).re + (1-κ) * f z := by
    simp [A, Complex.mul_re]
  refine ⟨A, ((differentiableOn_const _).mul dl).add (differentiableOn_const _), ?_, ?_, ?_⟩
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
    have he := power_cross hp hk (cf z hz) (cf x hx)
    rw [val z hz,val x hx] at he
    exact ⟨h,add_le_add (mul_le_mul_of_nonneg_left he (by linarith)) le_rfl⟩


  · intro x hx
    have he := integral_remainder hp hk hu (cf z hz) (cf x hx)
    rw [val x hx,val z hz] at he
    rw [ha]
    exact he

#print axioms slice_support
end Helson

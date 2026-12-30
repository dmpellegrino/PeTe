import PolynomialData

noncomputable section
namespace Helson
open scoped ComplexConjugate

variable {n : ℕ}

def sliceWeight (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (w z : ℂ)
    (y : Fin n → ℂ) :=
  (jac w z)^(p/2) * ‖MvPolynomial.eval (Function.update y j (phi w z)) P‖^(κ/2)

theorem sliceWeight_cont {p κ : ℝ} (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (Function.uncurry (sliceWeight p κ P j w))
      ((Metric.closedBall 0 1) ×ˢ (Set.univ : Set (Fin n → ℂ))) := by
  intro x hx
  have hz : ‖x.1‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx.1
  have hd := phi_denom hw hz
  have hc : ContinuousAt (fun v : ℂ × (Fin n → ℂ) => phi w v.1) x :=
    (phi_deriv hw hz).continuousAt.comp continuous_fst.continuousAt
  have hj : ContinuousAt (fun v : ℂ × (Fin n → ℂ) => jac w v.1) x := by
    unfold jac
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)
  have hu : ContinuousAt (fun v : ℂ × (Fin n → ℂ) =>
      Function.update v.2 j (phi w v.1)) x := continuous_snd.continuousAt.update j hc
  have he := P.continuous_eval.continuousAt.comp hu
  exact ((hj.rpow_const (Or.inr (by linarith : 0 ≤ p/2))).mul
    (he.norm.rpow_const (Or.inr (by linarith : 0 ≤ κ/2)))).continuousWithinAt

theorem sliceWeight_meas (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (w : ℂ) :
    Measurable (Function.uncurry (sliceWeight p κ P j w)) := by
  have hu : Measurable (fun v : ℂ × (Fin n → ℂ) => Function.update v.2 j (phi w v.1)) :=
    (measurable_update' (a := j)).comp (measurable_snd.prodMk
      (show Measurable (fun v : ℂ × (Fin n → ℂ) => phi w v.1) by unfold phi; fun_prop))
  have he := P.continuous_eval.measurable.comp hu
  unfold Function.uncurry sliceWeight
  exact Measurable.mul (by unfold jac; fun_prop) (he.norm.pow_const _)

theorem sliceWeight_nonneg (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    {w : ℂ} (hw : ‖w‖ < 1) (z : ℂ) (y : Fin n → ℂ) : 0 ≤ sliceWeight p κ P j w z y :=
  mul_nonneg (Real.rpow_nonneg (div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)) _)
    (Real.rpow_nonneg (norm_nonneg _) _)

#print axioms sliceWeight_cont
#print axioms sliceWeight_meas
#print axioms sliceWeight_nonneg
end Helson

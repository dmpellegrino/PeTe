import FractionalDecay
import MazurSchwarz
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

def ClockData.rotationControl (a : ClockData n p) (hp : 1 < p)
    (G : DiskHilbert (n+1) p) (κ C : ℝ) :=
  ∀ i, ∀ x : ℝ, 0 ≤ x → ∀ θ,
    let B := a.innerPart hp G i (clock a.H x)
    ‖B-turnOp hp (axisTurn i θ) B‖^2 ≤ C*‖a.residual hp G i‖^2*fracGap κ (exp x) θ

theorem ClockData.fractional_sum (a : ClockData n p) (hp : 1 < p)
    (hpk : p ≤ κ) (hu : κ ≤ 2) (G : DiskHilbert (n+1) p)
    (hr : 1 ≤ a.R) (he : a.H = 1-log (p-1))
    {C : ℝ} (hc : 0 ≤ C) (hg : a.rotationControl hp G κ C) :
    (∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤
      20000*C*∑ i, ‖a.residual hp G i‖^2 := by
  have h0 := sub_pos.mpr hp
  have h1 : 0 ≤ a.H := by
    rw [he]
    linarith [log_nonpos h0.le (show p-1 ≤ 1 by linarith)]
  have ht : exp (-a.H) ≤ κ-1 := by
    rw [he,show -(1-log (p-1)) = log (p-1)-1 by ring,exp_sub,exp_log h0]
    exact (div_le_self h0.le (one_le_exp_iff.mpr zero_le_one)).trans (by linarith)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (a.fractional_time hp (hp.trans_le hpk) hu G i hr h1
    (mul_nonneg hc (sq_nonneg _)) (hg i)).trans ?_
  have h2 : 0 < κ-1 := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ h2]
  have h3 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ C*‖a.residual hp G i‖^2 by positivity)
  linarith only [h3, show 0 ≤ C*‖a.residual hp G i‖^2*(κ-1) by positivity]

theorem concrete_fractional_sum (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) {R : ℝ} (hr : 1 ≤ R)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    let hk := hp.trans_le hpk
    let a := paperClock hp hk P hn hw R (1-log (p-1))
    let G := polyVector hp hk P
    ∀ C : ℝ, 0 ≤ C → a.rotationControl hp G κ C →
      (∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤
        200000*C*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P)/(p-1) := by
  intro hk a G C hC hg
  refine (a.fractional_sum hp hpk hu G hr rfl hC hg).trans ?_
  rw [le_div_iff₀ (sub_pos.mpr hp)]
  have h : (p-1)*(∑ i, ‖a.residual hp G i‖^2) ≤
      10*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P) :=
    original_sum hp hk P hn hw R _ hpk hu hc
  linarith only [mul_le_mul_of_nonneg_left h hC]

#print axioms concrete_fractional_sum
end Helson

import SliceSupport
import OriginalResidual
import WeightedSlice
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem admission_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    (j : Fin (n+1)) {w : ℂ} (hw : ‖w‖ < 1) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g w
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    admittedError p κ P j w ≤ (4*(1+270*stabilityConstant 1632)/(p-1)^2) * diskDeficit p g := by
  intro g f hl
  have hk := hp.trans_le hpk
  have cg := poly_marginal_cont hp hk P j
  have mg := recentered_meas p cg.measurable w
  have hg := recentered_nonneg p (poly_marginal_nonneg p κ P j) hw
  have ng := recentered_mass hp g hw (poly_marginal_mass hp hk P hn j)
  have hs := recentered_sqrt_mean hp hk P j hw
  obtain ⟨A,da,ha,hd,hr⟩ := slice_support hp hk hu P j hw
  have hn0 (x) : 0 ≤ sliceSquare p κ P j w x := integral_nonneg fun _ => sq_nonneg _
  have ht := weighted_slice_integral hp hpk hu f mg hg ng (centered_bdd hp cg hw) hs hl A da ha hd _ hn0 hr
  rw [show diskDeficit p f = diskDeficit p g from recentered_deficit hp g hw] at ht
  have hb := marginal_stability_by_levels hp hpk hu P hn j hw
    (order_of_capacity disk_capacity hp hk hu P hn j) hl
  have hd0 : 0 ≤ 1-f 0 := (integral_nonneg (fun z => sq_nonneg (√(f z)-√(f 0)))).trans
    (centered_hellinger hp f mg hg ng hs).2
  have he : 0 ≤ admittedError p κ P j w := integral_nonneg fun x => mul_nonneg (le_max_left _ _) (hn0 x)
  exact tail_algebra hp le_rfl (hpk.trans hu) (stability_pos (by norm_num : (1:ℝ) ≤ 1632))
    hd0 ((le_add_of_nonneg_right (sq_nonneg _)).trans hb)
    ((mul_le_mul_of_nonneg_right (show (p-1)/4 ≤ (p-1)/2 by linarith) he).trans ht)

def projectionConstant (p : ℝ) :=
  5*(4*(1+270*stabilityConstant 1632)/(p-1)^2 + log 4*(10*stabilityConstant 1632/(p-1)))

theorem projection_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) (R H : ℝ)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    let hk := hp.trans_le hpk
    let a := paperClock hp hk P hn hw R H
    let G := polyVector hp hk P
    a.weightedLoss hp G ≤ projectionConstant p * marginalLoss p (polynomialMarginal p κ P) := by
  intro hk a G
  let L := marginalLoss p (polynomialMarginal p κ P)
  have he : (∑ i, admittedError p κ P i (w i)) ≤
      (4*(1+270*stabilityConstant 1632)/(p-1)^2)*L := by
    unfold L marginalLoss
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => admission_bound hp hpk hu P hn i (hw i) (hc i)
  have hz : (∑ i, ‖a.residual hp G i‖^2) ≤ (10*stabilityConstant 1632/(p-1))*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hp),mul_comm]
    exact original_sum hp hk P hn hw R H hpk hu hc
  unfold ClockData.weightedLoss
  refine (Finset.sum_le_sum fun i _ => original_weight hp hk P hn hw R H i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (add_le_add he
    (mul_le_mul_of_nonneg_left hz (log_nonneg (by norm_num : (1:ℝ) ≤ 4)))) (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
  unfold projectionConstant L
  ring

#print axioms projection_bound
end Helson

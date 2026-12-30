import MarginalStability
import SecondPeak
import TwoCenters
import StabilityScale

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

variable {n : ℕ} {p κ : ℝ} {w : ℂ}

/-- Two large weighted values must be close in pseudohyperbolic distance. -/
theorem peak_separation (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (j : Fin n)
    (hw : ‖w‖ < 1) {u : ℂ} (hu : ‖u‖ < 1) :
    let g := polynomialMarginal p κ P j
    ‖shift w u‖^2 ≤ 8*((1-diskV p w*g w) + (1-diskV p u*g u)) := by
  let g := polynomialMarginal p κ P j
  have h := two_centers hp g (poly_marginal_cont hp hk P j).measurable
    (poly_marginal_mass hp hk P hn j) hw hu
  have ha := (marginal_center_bounds hp hk P hn j hw).2.1
  have hb := (marginal_center_bounds hp hk P hn j hu).2.1
  simpa only [sub_eq_add_neg, add_assoc] using second_peak_delta ha hb (norm_nonneg _) h

theorem marginal_support (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) (hw : ‖w‖ < 1) {C : ℝ} (hc : 1 ≤ C) :
    let f := recentered p (polynomialMarginal p κ P j) w
    1-f 0 ≤ splitDeficit C → ∀ z : ℂ, 3*localRadius C ≤ ‖z‖ → ‖z‖ ≤ 1 →
      diskV p z * f z ≤ threshold p (localRadius C) := by
  intro f hd z hz hb
  have hk := hp.trans_le hpk
  obtain ⟨hr,hs,hrc⟩ := radius_control hc
  have hsr : localRadius C ≤ 1/32 :=
    (le_mul_of_one_le_left hr.le hc).trans (hrc.trans (by norm_num))
  rcases hb.eq_or_lt with he|hl
  · rw [diskV, he, one_pow, sub_self, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
    exact Real.rpow_nonneg (by nlinarith) _
  let g := polynomialMarginal p κ P j
  have hu' := phi_open hw hl
  have h := two_centers hp g (poly_marginal_cont hp hk P j).measurable
    (poly_marginal_mass hp hk P hn j) hw hu'
  have he : shift w = phi (-w) := by
    funext x
    simp only [shift, phi, map_neg, neg_mul, sub_eq_add_neg, add_comm x]
  rw [he, phi_left hw hb] at h
  unfold f at hd ⊢
  rw [recentered_zero] at hd
  rw [diskV, recentered_weight p _ hw hb]
  exact second_peak hp (hpk.trans hu) hr hsr hd (marginal_center_bounds hp hk P hn j hw).2.1
    (marginal_center_bounds hp hk P hn j hu').2.1 (hz.trans h)

#print axioms peak_separation
#print axioms marginal_support
end Helson

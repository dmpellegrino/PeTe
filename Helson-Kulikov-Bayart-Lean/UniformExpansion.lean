import RotationFromCuts
import MarginalSupports
import SupportGap
import SupportSize

noncomputable section
namespace Helson
open MeasureTheory

variable {p κ : ℝ} {n : ℕ}

/-- An expansion at a weighted maximum from harmonic supports. -/
theorem expansion_of_supports (hp : 1 < p) (hu : p ≤ 2) {f : ℂ → ℝ}
    (hi : Integrable f (bergman p)) (ng : ∫ x, f x ∂bergman p = 1)
    (hm : 0 ≤ f 0) (hb : f 0 ≤ 1)
    (hl : (∫ x, |f x - 1| ∂bergman p)^2 ≤ 4*(1-f 0))
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0)
    (hs : DiskSupports f) : LocalExpansion 1632 f := by
  obtain ⟨A, dA, h0, ha⟩ := hs 0 (by simp)
  let H := fun x => A x - A 0
  have dh : DifferentiableOn ℂ H (Metric.closedBall 0 1) := dA.sub (differentiableOn_const _)
  have h0' : H 0 = 0 := sub_self _
  have ht (x : ℂ) (hx : ‖x‖ ≤ 1) : (H x).re ≤ f x - f 0 := by
    simp only [H, Complex.sub_re, h0]
    linarith only [ha x hx]
  refine ⟨H,dh,h0',?_⟩
  intro z hz
  refine ⟨support_quadratic hp hu hi hm hb hl hmax dh h0' ht z hz,
    sub_nonneg.mpr (ht z (by linarith)), ?_⟩
  have hR := support_remainder hp hu hi ng hs dA h0 ha (z := z) (by linarith)
  simp only [H, Complex.sub_re, h0]
  linarith only [hR, mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg z)]

theorem marginal_expansion (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {u : ℂ} (hu' : ‖u‖ < 1) :
    let f := recentered p (polynomialMarginal p κ P j) u
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) → LocalExpansion 1632 f := by
  intro f hmax
  have hk := hp.trans_le hpk
  have mg := (poly_marginal_cont hp hk P j).measurable
  have mf := recentered_meas p mg u
  have nf := recentered_mass hp _ hu' (poly_marginal_mass hp hk P hn j)
  have hf := recentered_nonneg p (poly_marginal_nonneg p κ P j) hu'
  have hb : f 0 ≤ 1 := by
    unfold f
    rw [recentered_zero]
    exact (marginal_center_bounds hp hk P hn j hu').1
  exact expansion_of_supports hp (hpk.trans hu) (sqrt_density hp f mf hf nf).1 nf
    (hf 0) hb (centered_L1 hp f mf hf nf (recentered_sqrt_mean hp hk P j hu'))
    hmax (marginal_supports hp hk P j hu')

#print axioms expansion_of_supports
#print axioms marginal_expansion
end Helson

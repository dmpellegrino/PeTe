import Affinity

noncomputable section
namespace Helson
open MeasureTheory Metric
open scoped Real

def poissonRatio (a : ℂ) := (1+a)/(1-a)

theorem poissonRatio_re (a : ℂ) :
    (poissonRatio a).re = (1-‖a‖^2)/(1+‖a‖^2-2*a.re) := by
  rw [poissonRatio, Complex.div_re, ← add_div, Complex.normSq_sub, Complex.normSq_one,
    one_mul, Complex.conj_re, Complex.sq_norm]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.normSq_apply]
  ring

theorem poissonRatio_circle (s t : ℝ) :
    (poissonRatio (Real.exp (-s) * Complex.exp (t*Complex.I))).re =
      (2*π)*poissonDensity s t := by
  rw [poissonRatio_re, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_one,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    zero_mul, sub_zero, poissonDensity]
  have hπ : 2*π ≠ 0 := by positivity
  rw [show 1 + Real.exp (-s)^2 - 2 * (Real.exp (-s) * Real.cos t) =
      (1-Real.exp (-s))^2 + 2*Real.exp (-s)*(1-Real.cos t) by ring,
      ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hπ]

def poissonHol (s u : ℝ) (z : ℂ) :=
  poissonRatio (Real.exp (-s) * Complex.exp ((-u:ℝ)*Complex.I) * z)

theorem poissonHol_diff {s : ℝ} (hs : 0 < s) (u : ℝ) :
    DiffContOnCl ℂ (poissonHol s u) (ball 0 1) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ one_ne_zero]
  let c : ℂ := Real.exp (-s) * Complex.exp ((-u:ℝ)*Complex.I)
  have hc : ‖c‖ < 1 := by
    rw [show c = Real.exp (-s) * Complex.exp ((-u:ℝ)*Complex.I) from rfl,
      norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have dd : DifferentiableOn ℂ (fun z : ℂ => c*z) (closedBall 0 1) :=
    differentiableOn_id.const_mul c
  refine ((differentiableOn_const 1).add dd).div ((differentiableOn_const 1).sub dd) ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have h : ‖c*z‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hc
  change (1:ℂ) - c*z ≠ 0
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact lt_irrefl _ h

theorem poissonHol_boundary (s u t : ℝ) :
    (poissonHol s u (Complex.exp (t*Complex.I))).re =
      (2*π)*poissonDensity s (u-t) := by
  rw [poissonHol, mul_assoc, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, neg_add_eq_sub, poissonRatio_circle]
  rw [show t-u = -(u-t) by ring]
  simp only [poissonDensity, Real.cos_neg]

theorem poissonHol_radial (s u : ℝ) :
    (poissonHol s u (Real.exp (-s) : ℂ)).re = (2*π)*poissonDensity (s+s) u := by
  rw [poissonHol, mul_right_comm, ← Complex.ofReal_mul, ← Real.exp_add, ← neg_add,
    poissonRatio_circle]
  simp only [poissonDensity, Real.cos_neg]

#print axioms poissonRatio_re
#print axioms poissonRatio_circle
#print axioms poissonHol_diff
#print axioms poissonHol_boundary
#print axioms poissonHol_radial
end Helson

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace TypicalBH
open MeasureTheory Real
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩
def kerC (r : ℝ) (z : Circle) := (1-r)/‖1-(r:ℂ)*z‖
lemma kerDen {r : ℝ} (hr : 0 < r) (h1 : r < 1) (z : Circle) :
    (1:ℂ)-(r:ℂ)*z ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le] at he
  exact h1.ne he.symm
lemma kerCont {r : ℝ} (hr : 0 < r) (h1 : r < 1) : Continuous (kerC r) := by
  unfold kerC
  exact continuous_const.div (by fun_prop) (fun z => norm_ne_zero_iff.mpr (kerDen hr h1 z))
lemma kerPow {r : ℝ} (h1 : r < 1) (z : Circle) (k : ℕ) :
    kerC r z ^ (2*k) = ((1+r/(1-r)^2*‖(1:ℂ)-z‖^2)^k)⁻¹ := by
  have hz : (z:ℂ).re^2 + (z:ℂ).im^2 = 1 := by
    simpa [Complex.normSq_apply, sq] using
      (show Complex.normSq (z:ℂ) = 1 by rw [← Complex.sq_norm, Circle.norm_coe,one_pow])
  have he : ‖(1:ℂ)-(r:ℂ)*z‖^2 = (1-r)^2+r*‖(1:ℂ)-z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    linear_combination (r^2-r)*hz
  rw [kerC,pow_mul,div_pow,he,← inv_pow]
  congr 1
  have hp : 0 < 1-r := by linarith
  rw [← inv_div, add_div, div_self (by positivity : (1-r)^2 ≠ 0)]
  ring

theorem kernelJensen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (f : Ω → ℂ) (k : ℕ) (hf : Integrable f ν)
    (hk : Integrable (fun z => ‖f z‖^(2*k)) ν) :
    ‖∫ z, f z ∂ν‖^(2*k) ≤ ∫ z, ‖f z‖^(2*k) ∂ν := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) _).trans ?_
  exact (convexOn_pow (𝕜 := ℝ) (2*k)).map_integral_le (by fun_prop)
    isClosed_Ici (Filter.Eventually.of_forall fun z => norm_nonneg (f z)) hf.norm hk
#print axioms kerPow
#print axioms kernelJensen
end
end TypicalBH

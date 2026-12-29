import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed

namespace TypicalBH
open MeasureTheory Real
noncomputable section
local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

variable (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

lemma meanGeometric {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) :
    (∫ z : Circle, (1 - (a:ℂ) * z)⁻¹ ∂ν) = 1 := by
  let F := fun n : ℕ => fun z : Circle => ((a:ℂ) * z)^n
  have hF (n) : Integrable (F n) ν := by
    have c : Continuous (F n) := by unfold F; fun_prop
    exact c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm (z : Circle) : ‖(a:ℂ)*z‖ = a := by simp [abs_of_nonneg ha, Circle.norm_coe]
  have hS : Summable fun n => ∫ z, ‖F n z‖ ∂ν := by
    simp only [F, norm_pow, hnorm, integral_const, probReal_univ, one_smul]
    exact summable_geometric_of_lt_one ha ha'
  have he (z : Circle) : (1 - (a:ℂ)*z)⁻¹ = ∑' n, F n z :=
    (tsum_geometric_of_norm_lt_one ((hnorm z).trans_lt ha')).symm
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hF hS]
  rw [tsum_eq_single 0]
  · simp [F]
  intro n hn
  let y := Circle.exp (π / n)
  have hy : (y:ℂ)^n ≠ 1 := by
    rw [← Circle.coe_pow]
    unfold y
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn : (n:ℝ) ≠ 0)]
    exact fun h => Circle.exp_pi_ne_one (Subtype.ext h)
  have h := integral_mul_left_eq_self (μ := ν) (F n) y
  have hm (z : Circle) : F n (y*z) = (y:ℂ)^n * F n z := by
    simp only [F, Circle.coe_mul, mul_pow]; ring
  simp only [hm, integral_const_mul] at h
  exact (mul_eq_zero.mp (show ((y:ℂ)^n - 1) * (∫ z, F n z ∂ν) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hy)

lemma scalarMajorant (z : Circle) {t : ℝ} (ht : 0 < t) :
    (1 + t^2 * ‖(1:ℂ)-z‖^2)⁻¹ ≤ 2 * ((1 + (t:ℂ)*(1-z))⁻¹).re := by
  let w := 1 + (t:ℂ)*(1-z)
  have hw : 1 ≤ w.re := by
    have hz := (Complex.re_le_norm (z:ℂ)).trans_eq (Circle.norm_coe z)
    simp only [w, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re]
    exact le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hz))
  have hn : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw; norm_num at hw
  have hnorm : ‖w‖ ≤ 1 + t * ‖(1:ℂ)-z‖ := by
    simpa [abs_of_pos ht] using norm_add_le (1:ℂ) ((t:ℂ)*(1-z))
  change _ ≤ 2 * (w⁻¹).re
  rw [Complex.inv_re, ← Complex.sq_norm, ← mul_div_assoc, ← one_div,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ 1 + t^2 * ‖(1:ℂ)-z‖^2))
  nlinarith [sq_nonneg (1 - t * ‖(1:ℂ)-z‖)]

theorem scalarC {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    (∫ z : Circle, ((1+s*‖(1:ℂ)-z‖^2)^k)⁻¹ ∂ν) ≤ 2 / √(k*s) := by
  let t := √(k*s)
  have ht : 0 < t := by unfold t; positivity
  let a := t/(1+t)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let W := fun z : Circle => 1 + (t:ℂ)*(1-z)
  have hn (z : Circle) : W z ≠ 0 := by
    have hz := (Complex.re_le_norm (z:ℂ)).trans_eq (Circle.norm_coe z)
    have h : 1 ≤ (W z).re := by
      simp only [W, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr hz))
    intro he; rw [he, Complex.zero_re] at h; norm_num at h
  have cw : Continuous (fun z => (W z)⁻¹) := by unfold W at *; fun_prop (disch := exact hn _)
  have iw : Integrable (fun z => (W z)⁻¹) ν :=
    cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (z : Circle) : (W z)⁻¹ = ((↑(1+t:ℝ) : ℂ))⁻¹ * (1 - (a:ℂ)*z)⁻¹ := by
    rw [← mul_inv]
    congr 1
    unfold W a
    rw [Complex.ofReal_div, mul_sub (↑(1+t:ℝ) : ℂ), mul_one, ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast
      (by positivity : (1+t:ℝ) ≠ 0)), Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hmean : (∫ z, (W z)⁻¹ ∂ν) = (↑(1+t:ℝ) : ℂ)⁻¹ := by
    simp_rw [he]
    rw [integral_const_mul, meanGeometric ν ha ha', mul_one]
  have ci : Continuous (fun z : Circle => ((1+s*‖(1:ℂ)-z‖^2)^k)⁻¹) := by
    fun_prop (disch := intro x; positivity)
  refine (integral_mono (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (iw.re.const_mul 2) ?_).trans ?_
  · intro z
    refine le_trans ?_ (scalarMajorant z ht)
    change ((1+s*‖(1:ℂ)-z‖^2)^k)⁻¹ ≤ _
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold t
    rw [sq_sqrt (by positivity), mul_assoc]
    exact one_add_mul_le_pow (by linarith [show 0 ≤ s*‖(1:ℂ)-z‖^2 by positivity]) k
  · rw [integral_const_mul, integral_re iw, hmean, ← Complex.ofReal_inv]
    change 2 * (1+t)⁻¹ ≤ 2 / t
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) ht (by linarith)

#print axioms scalarC
end
end TypicalBH

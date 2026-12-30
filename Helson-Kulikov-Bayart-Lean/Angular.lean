import Affinity
noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate Real

def shift (w z : ℂ) := (z-w)/(1-conj w*z)

theorem chord_sq (t : ℝ) :
    ‖Complex.exp (t*Complex.I) - 1‖^2 = 2-2*Real.cos t := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I, map_one, map_one, mul_one, Complex.exp_ofReal_mul_I_re]
  norm_num

theorem chord_lower {t : ℝ} (ht : |t| ≤ π) :
    t^2 ≤ 4 * ‖Complex.exp (t*Complex.I) - 1‖^2 := by
  have hm : |t/2| ≤ π/2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have h := Real.mul_abs_le_abs_sin hm
  have hp : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have he := (mul_le_mul_of_nonneg_right hp (abs_nonneg (t/2))).trans h
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow, sq_abs, sq_abs] at hs
  have hc := Real.cos_two_mul' (t/2)
  rw [show 2*(t/2) = t by ring] at hc
  rw [chord_sq]
  nlinarith [Real.sin_sq_add_cos_sq (t/2)]

theorem shift_sq (w : ℂ) (t : ℝ) :
    ‖shift w (turn t w)‖^2 =
      ‖w‖^2 * ‖Complex.exp (t*Complex.I)-1‖^2 /
      ((1-‖w‖^2)^2 + ‖w‖^2 * ‖Complex.exp (t*Complex.I)-1‖^2) := by
  let u := Complex.exp (t*Complex.I)
  have he : conj w * turn t w = ((‖w‖^2 : ℝ) : ℂ) * u := by
    unfold turn u
    rw [mul_comm (Complex.exp _), ← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
  have hd : ‖1 - ((‖w‖^2 : ℝ) : ℂ) * u‖^2 =
      (1-‖w‖^2)^2 + ‖w‖^2 * ‖Complex.exp (t*Complex.I)-1‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_sub, map_mul, one_mul, map_mul,
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq u, chord_sq]
    unfold u
    simp only [Complex.norm_exp_ofReal_mul_I, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
      Complex.normSq_one]
    ring
  unfold shift
  rw [he, norm_div, div_pow, hd, show turn t w-w = w*(u-1) by unfold turn u; ring,
    norm_mul, mul_pow]

theorem shift_lower {w : ℂ} (hw : ‖w‖ < 1) {t : ℝ} (ht : |t| ≤ π) :
    ‖w‖^2 * min 1 (((1-‖w‖^2)⁻¹)^2*t^2) ≤ 5*‖shift w (turn t w)‖^2 := by
  rw [shift_sq]
  let a := ‖w‖^2
  let d := ‖Complex.exp (t*Complex.I)-1‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have hd : 0 ≤ d := sq_nonneg _
  have ha1 : a < 1 := by unfold a; nlinarith [norm_nonneg w]
  have hb := sub_pos.mpr ha1
  let m := min 1 (((1-a)⁻¹)^2*t^2)
  have h : m*(1-a)^2 ≤ 4*d := by
    apply le_trans _ (chord_lower ht)
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    field_simp
  have h2 : m*(a*d) ≤ d := (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans
    (mul_le_of_le_one_left hd ha1.le)
  change a*m ≤ 5*(a*d/((1-a)^2+a*d))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h h2) ha]

theorem angular_gap (p : ℝ) (g : ℂ → ℝ) (hg : Measurable g)
    (hn : ∫ z, g z ∂bergman p = 1) (h0 : ∀ z, 0 ≤ g z)
    {w : ℂ} (hw : ‖w‖ < 1) {η t : ℝ} (htime : |t| ≤ π)
    (hm : ‖shift w (turn t w)‖ ≤ 2*η + ∫ z, |g z - g (turn t z)| ∂bergman p) :
    (1/80 : ℝ)*‖w‖^2*min 1 (((1-‖w‖^2)⁻¹)^2*t^2) - η^2/2 ≤ 1-affinity p g t := by
  have hi : Integrable g (bergman p) := by
    by_contra hh
    rw [integral_undef hh] at hn
    norm_num at hn
  have ht := turn_bergman p t
  have hj := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, (g ∘ turn t) z ∂bergman p) = 1 := by
    have h := integral_map ht.measurable.aemeasurable (hg.aestronglyMeasurable (μ := Measure.map (turn t) (bergman p)))
    rw [ht.map_eq, hn] at h
    exact h.symm
  have hr := rotation_bound g (g ∘ turn t) hi hj h0 (fun z => h0 _) hn he hm
  let b := 2*(1-affinity p g t)
  have hb : 0 ≤ b := by unfold b; linarith [affinity_le_one p g hg hn h0 t]
  change ‖shift w (turn t w)‖ ≤ 2*η + 2*Real.sqrt b at hr
  have hs : ‖shift w (turn t w)‖^2 ≤ 8*η^2 + 8*b := by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2, Real.sq_sqrt hb,
      sq_nonneg (η-Real.sqrt b)]
  unfold b at hs
  linarith only [hs, shift_lower hw htime]

#print axioms chord_sq
#print axioms chord_lower
#print axioms shift_sq
#print axioms shift_lower
#print axioms angular_gap
end Helson

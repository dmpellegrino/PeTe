import Means
noncomputable section
namespace Helson
open MeasureTheory

variable {p : ℝ}

theorem sqrt_density (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (ng : ∫ z, g z ∂bergman p = 1) :
    Integrable g (bergman p) ∧ Integrable (fun z => Real.sqrt (g z)) (bergman p) := by
  letI := bergman_probability hp
  have hi : Integrable g (bergman p) := by
    by_contra h
    rw [integral_undef h] at ng
    norm_num at ng
  refine ⟨hi, (hi.add (integrable_const (1:ℝ))).mono' mg.sqrt.aestronglyMeasurable ?_⟩
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  nlinarith [Real.sq_sqrt (hg z), sq_nonneg (Real.sqrt (g z) - 1/2)]

theorem centered_point {x : ℝ} (hx : 0 ≤ x) (a b : ℝ) :
    2*a*|x-1| + 4*b*Real.sqrt x ≤ (1+a^2+b^2)*(x+1) := by
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by linarith)
  have ht : |x-1|^2 + (2*Real.sqrt x)^2 = (x+1)^2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hx]
    ring
  linarith only [ht, sq_nonneg (a*(x+1)-|x-1|), sq_nonneg (b*(x+1)-2*Real.sqrt x)]

theorem centered_L1 (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (ng : ∫ z, g z ∂bergman p = 1)
    (h : Real.sqrt (g 0) ≤ ∫ z, Real.sqrt (g z) ∂bergman p) :
    (∫ z, |g z - 1| ∂bergman p)^2 ≤ 4*(1-g 0) := by
  letI := bergman_probability hp
  obtain ⟨hi, isq⟩ := sqrt_density hp g mg hg ng
  let a := (∫ z, |g z - 1| ∂bergman p)/2
  let b := Real.sqrt (g 0)
  have ic : Integrable (fun _ : ℂ => (1:ℝ)) (bergman p) := integrable_const _
  have ia : Integrable (fun z => |g z - 1|) (bergman p) := (hi.sub ic).abs
  have hc := integral_mono ((ia.const_mul (2*a)).add (isq.const_mul (4*b)))
    ((hi.add ic).const_mul (1+a^2+b^2)) (fun z => centered_point (hg z) a b)
  simp only [Pi.add_apply] at hc
  rw [integral_add (ia.const_mul _) (isq.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add hi ic, ng] at hc
  simp at hc
  unfold a b at hc
  nlinarith only [hc, Real.sq_sqrt (hg 0), mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (g 0))]

theorem centered_hellinger (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (ng : ∫ z, g z ∂bergman p = 1)
    (h : Real.sqrt (g 0) ≤ ∫ z, Real.sqrt (g z) ∂bergman p) :
    Integrable (fun z => (Real.sqrt (g z)-Real.sqrt (g 0))^2) (bergman p) ∧
    (∫ z, (Real.sqrt (g z)-Real.sqrt (g 0))^2 ∂bergman p) ≤ 1-g 0 := by
  letI := bergman_probability hp
  obtain ⟨hi, isq⟩ := sqrt_density hp g mg hg ng
  have ic : Integrable (fun _ : ℂ => g 0) (bergman p) := integrable_const _
  have hid (z : ℂ) : (Real.sqrt (g z)-Real.sqrt (g 0))^2 =
      (g z + g 0) - (2*Real.sqrt (g 0))*Real.sqrt (g z) := by
    rw [sub_sq, Real.sq_sqrt (hg z), Real.sq_sqrt (hg 0)]
    ring
  simp_rw [hid]
  refine ⟨(hi.add ic).sub (isq.const_mul _), ?_⟩
  have ic' : Integrable (fun z => g z + g 0) (bergman p) := hi.add ic
  rw [integral_sub ic' (isq.const_mul _), integral_add hi ic, integral_const_mul, ng]
  simp
  nlinarith only [Real.sq_sqrt (hg 0), mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (g 0))]

theorem centered_tail (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (ng : ∫ z, g z ∂bergman p = 1)
    (h : Real.sqrt (g 0) ≤ ∫ z, Real.sqrt (g z) ∂bergman p)
    {S : ℝ} (hs : 4 ≤ S) :
    (∫ z in {z | S < g z}, g z ∂bergman p) ≤ 4*(1-g 0) := by
  obtain ⟨hi, _⟩ := sqrt_density hp g mg hg ng
  obtain ⟨ih, hH⟩ := centered_hellinger hp g mg hg ng h
  have hh : g 0 ≤ 1 := by
    linarith [integral_nonneg (μ := bergman p) (fun z => sq_nonneg (Real.sqrt (g z)-Real.sqrt (g 0)))]
  have h1 : Real.sqrt (g 0) ≤ 1 := by simpa using Real.sqrt_le_sqrt hh
  have he : MeasurableSet {z | S < g z} := measurableSet_lt measurable_const mg
  rw [← integral_indicator he]
  apply le_trans (integral_mono (hi.indicator he) (ih.const_mul 4) ?_)
  · rw [integral_const_mul]
    linarith
  intro z
  by_cases hz : S < g z
  · rw [Set.indicator_of_mem (show z ∈ {z | S < g z} from hz)]
    have h2 : 2 ≤ Real.sqrt (g z) := by
      nlinarith [Real.sqrt_nonneg (g z), Real.sq_sqrt (hg z)]
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg (g z))
      (show Real.sqrt (g z) ≤ 2*(Real.sqrt (g z)-Real.sqrt (g 0)) by linarith) 2
    change g z ≤ 4 * (Real.sqrt (g z)-Real.sqrt (g 0))^2
    nlinarith only [ht, Real.sq_sqrt (hg z)]
  simp only [Set.indicator, Set.mem_setOf_eq, if_neg hz]
  positivity

#print axioms sqrt_density
#print axioms centered_point
#print axioms centered_L1
#print axioms centered_hellinger
#print axioms centered_tail
end Helson

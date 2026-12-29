import Uniform65
import Card65
namespace TypicalBH
open Real Filter Torus Radial MeasureTheory ProbabilityTheory Moments
noncomputable section
variable (hg : ∀ m n : ℕ, Frame.GeometricInput (full m n))
include hg

theorem bound65 {x y C η : ℝ} (hp : 0 < x) (hx : x < y) (hy : 0 < y) (hc : 0 < C) (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
    ∃ (M : ℕ) (q : ℝ), exp ((1-η)*height m n) ≤ M ∧
      exp (-((y^2+η)*height m n)) ≤ q ∧ q ≤ 1 ∧
      (gaussian (Coeff (full m n))).real
        {a | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} ≤
        exp (-(C^2*height m n))+(1-q)^M := by
  filter_upwards [bound64 hx hy hc he,card65 he,uniformHeight65 (eventually_gt_atTop (0:ℝ))]
    with m hb hcard hm
  intro n hn
  rcases le_or_gt ((log m)^2) (n:ℝ) with h|h
  · exact hb n h
  let _ : NeZero n := ⟨by omega⟩
  have hH := hm n hn
  refine ⟨_,exp (-(x^2*height m n)),hcard n hn h,exp_le_exp.mpr ?_,
    exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)),?_⟩
  · exact neg_le_neg (mul_le_mul_of_nonneg_right (by nlinarith) hH.le)
  · exact (ball65 (hg m n) hp hH).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem lowerTail65 {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      exp (-(x^2-1+ε)*height m n) ≤
      (gaussian (Coeff (full m n))).real
        {a | x * √(((full m n).card:ℝ)*height m n) < supDisc (full m n) (coeffs a)} := by
  let y := √(x^2+ε/2)
  have hy : y^2 = x^2+ε/2 := sq_sqrt (by positivity)
  have hxy : x < y := by nlinarith [show 0 ≤ y from sqrt_nonneg _]
  have hy1 := hx.trans hxy
  have heta : 0 < ε/6 := by positivity
  filter_upwards [bound65 hg (by linarith) hxy (by linarith) (C := √(y^2+3*(ε/6))) (by positivity) heta,
    uniformHeight65 (lower64 hy1 heta)] with m hb hl
  intro n hn
  obtain ⟨M,q,hM,hq,h1,hb'⟩ := hb n hn
  rw [sq_sqrt (by positivity)] at hb'
  have h := (hl n hn) M q hM hq h1
  rw [show y^2-1+3*(ε/6) = x^2-1+ε by linarith, ← neg_mul] at h
  refine h.trans ((sub_le_sub_left hb' 1).trans_eq ?_)
  have hm : MeasurableSet {a : Coeff (full m n) | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} :=
    measurableSet_le ((measurableSup _).comp measurable_coeffs) measurable_const
  rw [← probReal_compl_eq_one_sub hm]
  congr 1
  ext a
  simp

theorem lowerLevel65 {x ε : ℝ} (hx : 0 < x) (hx' : x < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (gaussian (Coeff (full m n))).real
        {a | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} ≤ ε := by
  let y := (x+1)/2
  have hy : 0 < y := by unfold y; positivity
  have hxy : x < y := by unfold y; linarith
  have h1 : y < 1 := by unfold y; linarith
  let η := (1-y^2)/4
  have hp : 0 < η := by unfold η; nlinarith
  have hs : y^2+η < 1-η := by unfold η; nlinarith
  filter_upwards [bound65 hg (by linarith) hxy hy (C := 1) one_pos hp,uniformHeight65 (low64 hs he)] with m hb hl
  intro n hn
  obtain ⟨M,q,hM,hq,hq1,h⟩ := hb n hn
  rw [one_pow, one_mul] at h
  exact h.trans ((hl n hn) M q hM hq hq1)
set_option maxHeartbeats 600000 in
theorem lowerMean65 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 2 ≤ n →
      (1-ε)*√(((full m n).card:ℝ)*height m n) ≤
      (∫ a, supDisc (full m n) (coeffs a) ∂gaussian (Coeff (full m n))) := by
  let r := min ε 1 / 2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/2 := by unfold r; gcongr; exact min_le_right _ _
  have hre : 2*r ≤ ε := by unfold r; linarith [min_le_left ε (1:ℝ)]
  have hx : 0 < 1-r := by linarith
  filter_upwards [lowerLevel65 hg hx (by linarith) hr] with m hb
  intro n hn
  let Λ := full m n
  let s := √((Λ.card:ℝ)*height m n)
  let A := {a : Coeff Λ | supDisc Λ (coeffs a) ≤ (1-r)*s}
  let μ := gaussian (Coeff Λ)
  have hm : MeasurableSet A :=
    measurableSet_le ((measurableSup Λ).comp measurable_coeffs) measurable_const
  have hp : 1-r ≤ μ.real Aᶜ := by
    rw [probReal_compl_eq_one_sub hm]
    exact sub_le_sub_left (hb n hn) _
  have hi := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun a => (sqrt_nonneg _).trans (parsevalDisc Λ (coeffs a)).2))
    (integrable64 Λ) ((1-r)*s)
  have hs : 0 ≤ s := sqrt_nonneg _
  have sub : Aᶜ ⊆ {a : Coeff Λ | (1-r)*s ≤ supDisc Λ (coeffs a)} := by
    intro a ha
    change ¬ supDisc Λ (coeffs a) ≤ (1-r)*s at ha
    exact (lt_of_not_ge ha).le
  calc
    _ ≤ ((1-r)*(1-r))*s := mul_le_mul_of_nonneg_right (by nlinarith) hs
    _ = (1-r)*s*(1-r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hp.trans (measureReal_mono sub)) (mul_nonneg hx.le hs)).trans hi

#print axioms bound65
#print axioms lowerTail65
#print axioms lowerLevel65
#print axioms lowerMean65
end
end TypicalBH


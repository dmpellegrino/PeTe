import Grid64
import SelectC
import Mills64
import Height64
import Threshold64
import Low64
import Lower64
namespace TypicalBH
open Real Filter Torus Radial MeasureTheory ProbabilityTheory Moments
noncomputable section

theorem bound64 {x y C η : ℝ} (hx : x < y) (hy : 0 < y) (hc : 0 < C) (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
    ∃ (M : ℕ) (q : ℝ), exp ((1-η)*height m n) ≤ M ∧
      exp (-((y^2+η)*height m n)) ≤ q ∧ q ≤ 1 ∧
      (gaussian (Coeff (full m n))).real
        {a | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} ≤
        exp (-(C^2*height m n))+(1-q)^M := by
  filter_upwards [selectC he, threshold64 (C := C) hx,
    uniformHeight64 ((eventually_gt_atTop (0:ℝ)).and (mills64 hy he))] with m hs ht hm
  intro n hn
  obtain ⟨hn2,hH,hq⟩ := hm n hn
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := hs n hn
  let _ : Nonempty (Fin ⌈exp ((1-η)*height m n)⌉₊) :=
    Fin.pos_iff_nonempty.mp (Nat.ceil_pos.mpr (exp_pos _))
  refine ⟨_,_, Nat.le_ceil _, ?_, measureReal_le_one,
    grid64 _ z hH hc ht.2.1 ht.2.2 ht.1 hz⟩
  exact le_trans hq (millsGaussian (by positivity))

theorem lemma64tail {x ε : ℝ} (hx : 1 < x) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
      exp (-(x^2-1+ε)*height m n) ≤
      (gaussian (Coeff (full m n))).real
        {a | x * √(((full m n).card:ℝ)*height m n) < supDisc (full m n) (coeffs a)} := by
  let y := √(x^2+ε/2)
  have hy : y^2 = x^2+ε/2 := sq_sqrt (by positivity)
  have hxy : x < y := by nlinarith [show 0 ≤ y from sqrt_nonneg _]
  have hy1 := hx.trans hxy
  have heta : 0 < ε/6 := by positivity
  filter_upwards [bound64 hxy (by linarith) (C := √(y^2+3*(ε/6))) (by positivity) heta,
    uniformHeight64 (lower64 hy1 heta)] with m hb hl
  intro n hn
  obtain ⟨M,q,hM,hq,h1,hb'⟩ := hb n hn
  rw [sq_sqrt (by positivity)] at hb'
  have h := (hl n hn).2 M q hM hq h1
  rw [show y^2-1+3*(ε/6) = x^2-1+ε by linarith, ← neg_mul] at h
  refine h.trans ((sub_le_sub_left hb' 1).trans_eq ?_)
  have hm : MeasurableSet {a : Coeff (full m n) | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} :=
    measurableSet_le ((measurableSup _).comp measurable_coeffs) measurable_const
  rw [← probReal_compl_eq_one_sub hm]
  congr 1
  ext a
  simp

theorem sublevel64 {x ε : ℝ} (hx : 0 < x) (hx' : x < 1) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
      (gaussian (Coeff (full m n))).real
        {a | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} ≤ ε := by
  let y := (x+1)/2
  have hy : 0 < y := by unfold y; positivity
  have hxy : x < y := by unfold y; linarith
  have h1 : y < 1 := by unfold y; linarith
  let η := (1-y^2)/4
  have hp : 0 < η := by unfold η; nlinarith
  have hs : y^2+η < 1-η := by unfold η; nlinarith
  filter_upwards [bound64 hxy hy (C := 1) one_pos hp,uniformHeight64 (low64 hs he)] with m hb hl
  intro n hn
  obtain ⟨M,q,hM,hq,hq1,h⟩ := hb n hn
  rw [one_pow, one_mul] at h
  exact h.trans ((hl n hn).2 M q hM hq hq1)
lemma integrable64 {n : ℕ} (Λ : Finset (Fin n → ℕ)) :
    Integrable (fun a : Coeff Λ => supDisc Λ (coeffs a)) (gaussian (Coeff Λ)) := by
  have hi : Integrable (fun a : Coeff Λ => a) (gaussian (Coeff Λ)) := gaussianId.integrable
  refine (hi.norm.const_mul (√(Λ.card:ℝ))).mono'
    ((measurableSup Λ).comp measurable_coeffs).aestronglyMeasurable ?_
  filter_upwards with a
  have h := supDiscBound (coeffs a)
  rw [coeff_energy, sqrt_sq (norm_nonneg _)] at h
  rw [Real.norm_of_nonneg ((sqrt_nonneg _).trans (parsevalDisc Λ (coeffs a)).2)]
  exact h

set_option maxHeartbeats 600000 in
theorem lemma64mean {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, (log m)^2 ≤ n →
      (1-ε)*√(((full m n).card:ℝ)*height m n) ≤
      (∫ a, supDisc (full m n) (coeffs a) ∂gaussian (Coeff (full m n))) := by
  let r := min ε 1 / 2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/2 := by unfold r; gcongr; exact min_le_right _ _
  have hre : 2*r ≤ ε := by unfold r; linarith [min_le_left ε (1:ℝ)]
  have hx : 0 < 1-r := by linarith
  filter_upwards [sublevel64 hx (by linarith) hr] with m hb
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

#print axioms bound64
#print axioms lemma64tail
#print axioms sublevel64
#print axioms lemma64mean
end
end TypicalBH

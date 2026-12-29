import Lemma64
namespace TypicalBH
open Radial Torus MeasureTheory Real

theorem ball65 {m n : ℕ} [NeZero n] (hg : Frame.GeometricInput (full m n))
    {x : ℝ} (hx : 0 < x) (hH : 0 < height m n) :
    (gaussian (Coeff (full m n))).real
      {a | supDisc (full m n) (coeffs a) ≤ x*√(((full m n).card:ℝ)*height m n)} ≤
      (1-exp (-(x^2*height m n)))^(full m n).card := by
  let s := x * √(height m n)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = x^2 * height m n := by rw [show s = x * √(height m n) from rfl, mul_pow, sq_sqrt hH.le]
  rw [← he]
  refine Frame.shiftedGrid _ hg hs (fun _ => 0) _
    (measurableSet_le ((measurableSup _).comp measurable_coeffs) measurable_const) ?_
  intro a ha z
  rw [add_zero]
  apply Frame.sampleEvent hs.le
  have hn := (sqrt_nonneg _).trans (parsevalDisc (full m n) (coeffs a)).2
  refine (pow_le_pow_left₀ hn ha 2).trans_eq ?_
  rw [mul_pow, sq_sqrt (by positivity), he]
  ring

#print axioms ball65
end TypicalBH

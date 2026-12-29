import PairNormalD
namespace TypicalBH
open Radial Real MeasureTheory
open scoped RealInnerProductSpace
theorem baseMaxD {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, |w i| = 1)
    {t : ℝ} (ht : 0 < t) :
    (gaussian (EuclideanSpace ℝ ι)).real {a | t < |∑ i, a i * w i|} ≤
      (Fintype.card ι:ℝ)/2/t^2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 w
  have he (a : EuclideanSpace ℝ ι) : ⟪v,a⟫ = ∑ i, a i * w i := by
    rw [PiLp.inner_apply]
    simp [v, RCLike.inner_apply]
  have hn : ‖v‖ ^ 2 = (Fintype.card ι:ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [v, Real.norm_eq_abs, hw]
  have hi : MemLp (fun a => ⟪v,a⟫) 2 (gaussian (EuclideanSpace ℝ ι)) :=
    (gaussianId.map (innerSL ℝ v)).memLp_two
  have hj : Integrable (fun a => ⟪v,a⟫ * ⟪v,a⟫) (gaussian (EuclideanSpace ℝ ι)) :=
    hi.integrable_mul hi
  have hb := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => mul_self_nonneg _)) hj (t^2)
  rw [gaussianCross, real_inner_self_eq_norm_sq, hn] at hb
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg t)) hb
  intro a ha
  change t^2 ≤ ⟪v,a⟫ * ⟪v,a⟫
  rw [he, ← sq, ← sq_abs (∑ i, a i * w i)]
  exact pow_le_pow_left₀ ht.le (le_of_lt ha) 2

#print axioms baseMaxD
end TypicalBH

import Comparison
import Evaluation
import Independent
import Mills
import RadialLaw

namespace TypicalBH
open MeasureTheory ProbabilityTheory Real Filter Topology Moments Radial Torus
noncomputable section
variable {n m : ℕ} (Λ : Finset (Fin n → ℕ)) [Nonempty ↥Λ]

omit [Nonempty ↥Λ] in
lemma cov64 (z w : T n) :
    (∫ a, evaluation Λ z a * evaluation Λ w a ∂gaussian (Coeff Λ)) =
      (Q Λ (z / w)).re / Λ.card := by
  simp_rw [eval_inner]
  rw [gaussianCross, eval_gram]

theorem grid64 {M : ℕ} [Nonempty (Fin M)] (z : Fin M → T n)
    {H δ C x y : ℝ} (hH : 0 < H) (hc : 0 < C) (hd : 0 < δ) (hd' : δ < 1)
    (ht : √δ*C+x ≤ √(1-δ)*y)
    (hz : ∀ i j, i ≠ j → ‖Q Λ (z i / z j)‖ / Λ.card ≤ δ) :
    (gaussian (Coeff Λ)).real {a | supDisc Λ (coeffs a) ≤ x*√(Λ.card*H)} ≤
      exp (-(C^2*H)) + (1-(gaussianReal 0 1).real (Set.Ioi (y*√(2*H))))^M := by
  have hn : 0 < (Λ.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  have mx (i : Fin M) : Measurable (evaluation Λ (z i)) := by
    unfold evaluation poly coeffs
    fun_prop
  have mean (u : T n) : (∫ a, evaluation Λ u a ∂gaussian (Coeff Λ)) = 0 := by
    simp_rw [eval_inner]
    have hi : Integrable (fun a : Coeff Λ => a) (gaussian (Coeff Λ)) := gaussianId.integrable
    rw [integral_inner hi, gaussianMean, inner_zero_right]
  have var (u : T n) : (∫ a, evaluation Λ u a ^ 2 ∂gaussian (Coeff Λ)) = 1 := by
    simp_rw [sq]
    rw [cov64]
    simp [Q, div_self hn.ne']
  have co (i j : Fin M) (h : i ≠ j) :
      (∫ a, evaluation Λ (z i) a * evaluation Λ (z j) a ∂gaussian (Coeff Λ)) ≤ δ := by
    rw [cov64]
    exact (div_le_div_of_nonneg_right (Complex.re_le_norm _) hn.le).trans (hz i j h)
  have hs := compareCommon (h := x*√(2*H)) (fun i => evaluation Λ (z i)) Independent.Z
    (eval_joint Λ z gaussianId) Independent.hZ mx Independent.mz (fun i => mean _)
    Independent.z0 (fun i => var _) Independent.z2 hd hd' co
  refine le_trans (le_trans (measureReal_mono ?_) hs) ?_
  · intro a ha
    change supDisc Λ (coeffs a) ≤ x*√(Λ.card*H) at ha
    change (⨆ i, evaluation Λ (z i) a) ≤ x*√(2*H)
    apply ciSup_le
    intro i
    let u := z i
    let v : Fin n → Disc := fun j => ⟨u j, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (Circle.norm_coe _).le⟩
    have c : Continuous (discPoly Λ (coeffs a)) := by unfold discPoly; fun_prop
    let _ : CompactSpace Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    have hb : ‖poly Λ (coeffs a) u‖ ≤ supDisc Λ (coeffs a) :=
      le_ciSup (isCompact_range c.norm).bddAbove v
    unfold evaluation
    refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hb.trans ha))
      (sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm, ← sqrt_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ hn.ne']
  · let A := {w | Independent.Z (M := M) none w ≤ -(C*√(2*H))}
    let B := {w | ∀ i : Fin M, Independent.Z (some i) w ≤ y*√(2*H)}
    refine le_trans (measureReal_mono (s₂ := A ∪ B) (μ := Independent.ν M) ?_) ((measureReal_union_le _ _).trans ?_)
    · intro w hw
      by_cases ha : w ∈ A
      · exact Or.inl ha
      right
      intro i
      change ¬ Independent.Z none w ≤ -(C*√(2*H)) at ha
      have hi := hw i
      unfold comparator at hi
      apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos (sub_pos.mpr hd'))
      linarith only [hi, mul_le_mul_of_nonneg_right ht (sqrt_nonneg (2*H)),
        mul_le_mul_of_nonneg_left (le_of_not_ge ha) (sqrt_nonneg δ)]
    · refine add_le_add ?_ (Independent.hprod _).le
      refine (normalChernoff (Independent.mapZ none) (C*√(2*H)) (by positivity)).trans_eq ?_
      rw [mul_pow, sq_sqrt (by positivity)]
      congr 1
      ring
#print axioms grid64
end
end TypicalBH

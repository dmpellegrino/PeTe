import FullLimits
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section
variable {n m : ℕ} {Λ : Finset (Fin n → ℕ)} [Nonempty ↥Λ]

def numeratorC (m : ℕ) (a : Coeff Λ) : ℝ :=
  (∑ i, ‖a i‖ ^ (2 * (m:ℝ) / (m + 1))) ^ (((m:ℝ)+1)/(2*m)) /
    (Λ.card:ℝ)^(((m:ℝ)+1)/(2*m))
def denominatorC (H : ℝ) (a : Coeff Λ) : ℝ := supDisc Λ (coeffs a) / √((Λ.card:ℝ)*H)

lemma quotientC (hm : 0 < m) (H : ℝ) (a : Coeff Λ) :
    √H / (Λ.card:ℝ)^(1/(2*(m:ℝ))) * ratio m (coeffs a) =
    numeratorC m a / denominatorC H a := by
  have hn : 0 < (Λ.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  unfold numeratorC denominatorC ratio coeffs
  rw [show ((m:ℝ)+1)/(2*m) = 1/2 + 1/(2*(m:ℝ)) by field_simp,
    Real.rpow_add hn, ← Real.sqrt_eq_rpow, sqrt_mul hn.le]
  rw [div_div_eq_mul_div]
  field_simp

lemma transferBorel (hm : 0 < m) (B : Set ℝ) (hb : MeasurableSet B) :
    (uniformSphere (volume : Measure (Coeff Λ))) {x | sphereRatio m x ∈ B} =
    (gaussian (Coeff Λ)) {a | ratio m (coeffs a) ∈ B} := by
  have hs : MeasurableSet {x : S (Coeff Λ) | sphereRatio m x ∈ B} :=
    measurable_sphereRatio m hb
  rw [← gaussian_direction, Measure.map_apply measurable_direction hs]
  apply measure_congr
  filter_upwards [ratio_direction_ae (Λ := Λ) hm] with a ha
  exact congrArg (fun r => r ∈ B) ha

theorem transferC (hm : 0 < m) (H : ℝ) (B : Set ℝ) (hb : MeasurableSet B) :
    (uniformSphere (volume : Measure (Coeff Λ))).real
      {x | √H / (Λ.card:ℝ)^(1/(2*(m:ℝ))) * sphereRatio m x ∈ B} =
    (gaussian (Coeff Λ)).real {a | numeratorC m a / denominatorC H a ∈ B} := by
  let k := √H / (Λ.card:ℝ)^(1/(2*(m:ℝ)))
  have h := transferBorel (Λ := Λ) hm ((fun x => k*x) ⁻¹' B)
    ((show Measurable (fun x : ℝ => k*x) by fun_prop) hb)
  refine (congrArg ENNReal.toReal h).trans ?_
  unfold Measure.real
  apply congrArg ENNReal.toReal
  apply congrArg (gaussian (Coeff Λ))
  ext a
  exact iff_of_eq (congrArg (fun r => r ∈ B) (quotientC hm H a))

lemma quotientDeviation {u v ε : ℝ} (he : 0 < ε)
    (hu : |u-1| ≤ min (1/2) (ε/4)) (hv : |v-1| ≤ min (1/2) (ε/4)) :
    |u/v-1| ≤ ε := by
  have hv' := (abs_le.mp (hv.trans (min_le_left _ _))).1
  have vp : 0 < v := by linarith
  rw [div_sub_one vp.ne', abs_div, abs_of_pos vp, div_le_iff₀ vp]
  have ht := abs_sub_le u 1 v
  rw [abs_sub_comm 1 v] at ht
  nlinarith [hu.trans (min_le_right _ _), hv.trans (min_le_right _ _)]

#print axioms quotientC
#print axioms transferC
#print axioms quotientDeviation
end
end TypicalBH


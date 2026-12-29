import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory
namespace TypicalBH.Independent
noncomputable section

def ν (M : ℕ) := Measure.pi (fun _ : Option (Fin M) => gaussianReal 0 1)
variable {M : ℕ}
instance : IsProbabilityMeasure (ν M) := by unfold ν; infer_instance
def Z (i : Option (Fin M)) (w : Option (Fin M) → ℝ) := w i
lemma mz (i : Option (Fin M)) : Measurable (Z i) := measurable_pi_apply i
lemma mapZ (i : Option (Fin M)) : (ν M).map (Z i) = gaussianReal 0 1 :=
  (measurePreserving_eval (fun _ : Option (Fin M) => gaussianReal 0 1) i).map_eq
lemma independent : iIndepFun Z (ν M) :=
  iIndepFun_pi (X := fun _ : Option (Fin M) => id) (μ := fun _ => gaussianReal 0 1)
    (fun _ => measurable_id.aemeasurable)

lemma hZ : HasGaussianLaw (fun w i => Z i w) (ν M) := by
  apply independent.hasGaussianLaw
  intro i
  constructor
  rw [mapZ]
  infer_instance

lemma z0 (i : Option (Fin M)) : ∫ w, Z i w ∂ν M = 0 := by
  have h := integral_map (mz i).aemeasurable (f := fun y : ℝ => y) (μ := ν M)
    measurable_id.aestronglyMeasurable
  rw [mapZ, integral_id_gaussianReal] at h
  exact h.symm

lemma z2 (i j : Option (Fin M)) :
    (∫ w, Z i w * Z j w ∂ν M) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst j
    have hm := integral_map (mz i).aemeasurable (f := fun y : ℝ => y^2) (μ := ν M)
      (by fun_prop)
    rw [mapZ] at hm
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    simpa [sq] using hm.symm.trans (by simpa using hv : (∫ y, y^2 ∂gaussianReal 0 1) = 1)
  · rw [(independent.indepFun h).integral_fun_mul_eq_mul_integral
      (mz i).aestronglyMeasurable (mz j).aestronglyMeasurable, z0, zero_mul]

lemma hprod (x : ℝ) :
    (ν M).real {w | ∀ i, Z (some i) w ≤ x} =
      (1 - (gaussianReal 0 1).real (Set.Ioi x))^M := by
  let A := fun i : Fin M => Z (some i) ⁻¹' Set.Iic x
  have h : iIndepFun (fun i : Fin M => Z (some i)) (ν M) :=
    independent.precomp (Option.some_injective _)
  have ha (i : Fin M) : (ν M).real (A i) = 1 - (gaussianReal 0 1).real (Set.Ioi x) := by
    have he := Measure.map_apply (μ := ν M) (mz (some i)) (measurableSet_Iic (a := x))
    rw [mapZ] at he
    change ((ν M) (Z (some i) ⁻¹' Set.Iic x)).toReal = _
    rw [← he, ← Set.compl_Ioi]
    exact probReal_compl_eq_one_sub measurableSet_Ioi
  have hi := h.meas_iInter (s := A) (fun _ => ⟨_, measurableSet_Iic, rfl⟩)
  rw [show {w | ∀ i, Z (some i) w ≤ x} = ⋂ i, A i by ext; simp [A]]
  unfold Measure.real
  rw [hi, ENNReal.toReal_prod]
  change (∏ i, (ν M).real (A i)) = _
  simp [ha]
  rfl

#print axioms hZ
#print axioms z0
#print axioms z2
#print axioms hprod
end
end TypicalBH.Independent


module
public import APSS_AbsorptionDeterministic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public section
open MeasureTheory
open scoped ENNReal
namespace APSS

/-- Hölder step in the absorption lemma, using only integrable r-th powers. -/
theorem absorption_holder_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M D : Ω → ℝ) (h q : ℝ) (hh : 0 < h) (hq : 1 < q)
    (hM : Measurable M) (hD : Measurable D)
    (hM0 : ∀ ω, 0 ≤ M ω) (hD0 : ∀ ω, 0 ≤ D ω)
    (hMi : Integrable (fun ω => (M ω)^(h*q)) μ)
    (hDi : Integrable (fun ω => (D ω)^(h*q)) μ) :
    (∫ ω, ((M ω)^(q-1)*D ω)^h ∂μ) ≤
      (∫ ω, (M ω)^(h*q) ∂μ)^((q-1)/q) *
        (∫ ω, (D ω)^(h*q) ∂μ)^(1/q) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  let s : ℝ := q/(q-1)
  have hs : q.HolderConjugate s := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  let F : Ω → ℝ := fun ω => (M ω)^(h*(q-1))
  let G : Ω → ℝ := fun ω => (D ω)^h
  have hF0 (ω : Ω) : 0 ≤ F ω := Real.rpow_nonneg (hM0 ω) _
  have hG0 (ω : Ω) : 0 ≤ G ω := Real.rpow_nonneg (hD0 ω) _
  have hFe (ω : Ω) : (F ω)^s = (M ω)^(h*q) := by
    dsimp [F,s]
    rw [← Real.rpow_mul (hM0 ω)]
    congr 1
    field_simp
  have hGe (ω : Ω) : (G ω)^q = (D ω)^(h*q) := by
    dsimp [G]
    rw [← Real.rpow_mul (hD0 ω)]
  have hF : MemLp F (ENNReal.ofReal s) μ := by
    apply (integrable_norm_rpow_iff
      ((hM.pow measurable_const).aestronglyMeasurable : AEStronglyMeasurable F μ)
      (by simp [hs.symm.pos]) ENNReal.ofReal_ne_top).1
    have he : (fun ω => ‖F ω‖ ^ (ENNReal.ofReal s).toReal) = (fun ω => (M ω)^(h*q)) := by
      funext ω
      rw [Real.norm_of_nonneg (hF0 ω), ENNReal.toReal_ofReal hs.symm.nonneg, hFe]
    rw [he]
    exact hMi
  have hG : MemLp G (ENNReal.ofReal q) μ := by
    apply (integrable_norm_rpow_iff
      ((hD.pow measurable_const).aestronglyMeasurable : AEStronglyMeasurable G μ)
      (by simp [hq0]) ENNReal.ofReal_ne_top).1
    have he : (fun ω => ‖G ω‖ ^ (ENNReal.ofReal q).toReal) = (fun ω => (D ω)^(h*q)) := by
      funext ω
      rw [Real.norm_of_nonneg (hG0 ω), ENNReal.toReal_ofReal hq0.le, hGe]
    rw [he]
    exact hDi
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hs.symm
    (Filter.Eventually.of_forall hF0) (Filter.Eventually.of_forall hG0) hF hG
  simp_rw [hFe,hGe] at H
  have he (ω : Ω) : ((M ω)^(q-1)*D ω)^h = F ω*G ω := by
    dsimp [F,G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hM0 ω) _) (hD0 ω),
      ← Real.rpow_mul (hM0 ω), mul_comm (q-1) h]
  simp_rw [he]
  rw [show 1/s = (q-1)/q by dsimp [s]; field_simp] at H
  exact H

#print axioms absorption_holder_power
end APSS

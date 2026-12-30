import CrossIntegral
import DistributionData

noncomputable section
namespace Helson
open MeasureTheory Set

variable {p t : ℝ} {u v : ℂ → ℝ} {E F : ℝ}

theorem layer_comparison (hp : 1 < p) (a : LayerData p u E) (b : LayerData p v F)
    (ho : TailOrder (-(1/p)) (fun x => layerTail u x - layerTail v x))
    (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ z, (cutG t (v z) - cutG t (u z)) * tauWeight z ∂diskArea) * p ≤ F - E := by
  let d := fun x => layerTail u x - layerTail v x
  have hp' : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hq : -1 < -(1/p) := by
    have : 1/p < 1 := (div_lt_one hp0).mpr hp
    linarith
  have hc : (p-1)*(1/(-(1/p)+1)) = p := by
    have : 0 < -(1/p)+1 := by linarith
    rw [← mul_div_assoc, div_eq_iff this.ne', mul_add p, mul_neg, mul_div_cancel₀ _ hp0.ne']
    ring
  have hi : IntegrableOn d (Ioc (0:ℝ) 1) := a.tailInt.sub b.tailInt
  have he : (∫ x in Ioc (0:ℝ) 1, d x) = 0 := by
    unfold d
    rw [integral_sub a.tailInt b.tailInt]
    apply sub_eq_zero.mpr
    exact mul_left_cancel₀ hp'.ne' (a.mass.trans b.mass.symm)
  have hl : IntegrableOn (fun x => Real.log x * d x) (Ioc (0:ℝ) 1) := by
    simp only [d, mul_sub]
    exact a.logInt.sub b.logInt
  have h := mul_le_mul_of_nonneg_left (cross_integral hq ho hi hl he ht.1) hp'.le
  simp only [mul_sub] at h
  rw [integral_sub a.logInt b.logInt,
    integral_sub (slope_integrable a.tailInt ht.1) (slope_integrable b.tailInt ht.1),
    mul_sub, a.logMass, b.logMass, ← mul_assoc, hc] at h
  obtain ⟨ia,ca⟩ := layer_cut a.meas a.range a.massInt ht
  obtain ⟨ib,cb⟩ := layer_cut b.meas b.range b.massInt ht
  rw [ca, cb] at h
  simp_rw [sub_mul]
  rw [integral_sub ib ia]
  linarith only [h]

#print axioms layer_comparison
end Helson

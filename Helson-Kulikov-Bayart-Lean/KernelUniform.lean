import EarlyScale
import InnerMass
import LocalMotion
import ClockEnvelope
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p κ : ℝ}

def earlyConstant : ℝ := 6144 * envelopeConstant * 20
def kernelConstant : ℝ := earlyConstant + 24576

namespace ClockData
variable (a : ClockData n p) (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (hw : ∀ i, ‖a.w i‖ < 1) (hr : 1 ≤ a.R) (hH : 0 ≤ a.H)
    (hb : ∀ i, a.B i = concreteKernel hp (hp.trans_le hk) (hw i))
include hp hk hu hw hr hH hb

theorem early_point (i : Fin (n+1)) {t : ℝ} (ht : t ∈ Ico a.start (a.onset i)) :
    a.kernelEnergy i t ≤ (6144*envelopeConstant*exp (-a.H)*(1/(1+log (diskK a.w i))^4))*
      exp ((t-a.onset i)/20) := by
  obtain ⟨ho,x,hx,ex⟩ := a.early_scale hw hr i ht
  have ht0 : 0 ≤ t := by
    rw [← ex,clock]
    exact add_nonneg (add_nonneg hH hx.1) (mul_nonneg (by norm_num)
      (log_nonneg (by linarith [hx.1])))
  rw [kernelEnergy,if_neg (not_le.mpr ht.2)]
  subst t
  have hs : a.innerSet (clock a.H x) ⊆ {z | radialDepth z ≤ x} :=
    fun _ hz => a.inner_depth hx.1 hz
  refine (masked_gain _ hx.1 ht0 (local_motion_gap hp hk hu a i (hw i) (hb i) hs)).trans ?_
  have hm := a.inner_mass hp (hp.trans_le hk) i (hw i) (hb i) hx.1
  have he := exp_le_exp.mpr (show x-log (diskK a.w i) ≤ (x-log (diskK a.w i))/2 by
    linarith [hx.2])
  refine (mul_le_mul_of_nonneg_left (hm.trans he) (by positivity)).trans ?_
  rw [ho]
  linarith only [clock_envelope a.H hx.1 hx.2]

theorem early_bound (i : Fin (n+1)) :
    a.early i ≤ earlyConstant * exp (-a.H)*(1/(1+log (diskK a.w i))^4) := by
  obtain ⟨hi,he⟩ := envelope_integral a.start (a.onset i)
  let C := 6144*envelopeConstant*exp (-a.H)*(1/(1+log (diskK a.w i))^4)
  have hc : 0 ≤ C := by
    have := envelopeConstant_pos
    unfold C
    positivity
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    show 0 ≤ a.kernelEnergy i t from one_nonneg _ _) (hi.const_mul C) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact a.early_point hp hk hu hw hr hH hb i ht
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he hc).trans_eq ?_
    unfold C earlyConstant
    ring

theorem early_sum (he : scale (radii a.w) (diskK a.w) (1/a.R) = (log a.R)^4) :
    (∑ i ∈ Finset.univ.filter (fun j => a.R < diskK a.w j), a.early i) ≤
      earlyConstant * exp (-a.H) := by
  have hv : (fun i => 1-(diskK a.w i)⁻¹) = radii a.w := by
    funext i
    simp [diskK,radii]
  rw [← hv] at he
  have h := scale_high_sum (diskK a.w) (diskK_ge hw) hr he
  refine (Finset.sum_le_sum fun i _ => a.early_bound hp hk hu hw hr hH hb i).trans ?_
  rw [← Finset.mul_sum]
  have := envelopeConstant_pos
  exact mul_le_of_le_one_right (by unfold earlyConstant; positivity) h.le

theorem kernel_uniform (he : scale (radii a.w) (diskK a.w) (1/a.R) = (log a.R)^4) :
    (∑ i, ∫ t in Ici a.start, a.kernelEnergy i t) ≤ kernelConstant * exp (-a.H) := by
  rw [kernelConstant,add_mul]
  exact (a.kernel_reduction hp hk hu hw hr hH he hb).trans
    (add_le_add (a.early_sum hp hk hu hw hr hH hb he) le_rfl)

#print axioms kernel_uniform
end ClockData
end Helson

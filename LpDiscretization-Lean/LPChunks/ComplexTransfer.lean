import Mathlib

open MeasureTheory Real

namespace PTCost

noncomputable section

def angularMass (p : ℝ) := ∫ t in (0:ℝ)..2*π, |Real.cos t| ^ p

theorem angularMass_pos {p : ℝ} (hp : 0 ≤ p) : 0 < angularMass p := by
  have h : (0:ℝ) < 2*π := by positivity
  apply intervalIntegral.integral_pos h
  · exact ((Real.continuous_rpow_const hp).comp Real.continuous_cos.abs).continuousOn
  · intro x _
    exact Real.rpow_nonneg (abs_nonneg _) _
  · exact ⟨0, ⟨le_rfl,h.le⟩, by simp⟩

def turn (t : ℝ) : ℂ := (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

theorem turn_power (z : ℂ) (t p : ℝ) :
    |(turn t * z).re| ^ p = ‖z‖ ^ p * |Real.cos (t + z.arg)| ^ p := by
  have e : (turn t * z).re = ‖z‖ * Real.cos (t + z.arg) := by
    simp [turn, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re, Real.cos_add, mul_sub,
      mul_left_comm ‖z‖, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  rw [e, abs_mul, abs_of_nonneg (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]

theorem turn_integral (z : ℂ) (p : ℝ) :
    (∫ t in (0:ℝ)..2*π, |(turn t * z).re| ^ p) = ‖z‖ ^ p * angularMass p := by
  let f := fun t : ℝ => |Real.cos t| ^ p
  have h : Function.Periodic f (2*π) := by
    intro t
    simp [f]
  simp_rw [turn_power]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right f]
  rw [zero_add, add_comm (2*π), h.intervalIntegral_add_eq z.arg 0, zero_add]
  rfl

variable {ι : Type*} [Fintype ι]

def projectedMoment (p : ℝ) (z : ι → ℂ) (w : ι → ℝ) (t : ℝ) :=
  ∑ i, w i * |(turn t * z i).re| ^ p

theorem projected_continuous {p : ℝ} (hp : 0 ≤ p) (z : ι → ℂ) (w : ι → ℝ) :
    Continuous (projectedMoment p z w) := by
  unfold projectedMoment
  apply continuous_finset_sum
  intro i _
  apply continuous_const.mul
  exact (Real.continuous_rpow_const hp).comp
    (show Continuous (fun t => |(turn t * z i).re|) by unfold turn; fun_prop)

theorem projected_integral {p : ℝ} (hp : 0 ≤ p) (z : ι → ℂ) (w : ι → ℝ) :
    (∫ t in (0:ℝ)..2*π, projectedMoment p z w t) =
      (∑ i, w i * ‖z i‖ ^ p) * angularMass p := by
  unfold projectedMoment
  rw [intervalIntegral.integral_finset_sum, Finset.sum_mul]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, turn_integral, mul_assoc]
  · intro i _
    apply Continuous.intervalIntegrable
    apply continuous_const.mul
    exact (Real.continuous_rpow_const hp).comp
      (show Continuous (fun t => |(turn t * z i).re|) by unfold turn; fun_prop)

theorem complex_moment_transfer {p : ℝ} (hp : 0 ≤ p) (z : ι → ℂ) (u v : ι → ℝ)
    (h : ∀ t, projectedMoment p z u t ≤ projectedMoment p z v t) :
    ∑ i, u i * ‖z i‖ ^ p ≤ ∑ i, v i * ‖z i‖ ^ p := by
  apply le_of_mul_le_mul_right _ (angularMass_pos hp)
  rw [← projected_integral hp, ← projected_integral hp]
  exact intervalIntegral.integral_mono (by positivity)
    ((projected_continuous hp z u).intervalIntegrable _ _)
    ((projected_continuous hp z v).intervalIntegrable _ _) h

#print axioms angularMass_pos
#print axioms turn_power
#print axioms turn_integral
#print axioms projected_continuous
#print axioms projected_integral
#print axioms complex_moment_transfer

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]

def realRows (a : ι → E →ₗ[ℂ] ℂ) (i : ι) : E →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((a i).restrictScalars ℝ)

/-- A comparison of two weighted moments of real parts on the entire
realification transfers to complex moduli with the very same weights. -/
theorem realRows_transfer {p : ℝ} (hp : 0 ≤ p) (a : ι → E →ₗ[ℂ] ℂ)
    (u v : ι → ℝ)
    (h : ∀ y, ∑ i, u i * |realRows a i y| ^ p ≤ ∑ i, v i * |realRows a i y| ^ p)
    (y : E) :
    ∑ i, u i * ‖a i y‖ ^ p ≤ ∑ i, v i * ‖a i y‖ ^ p := by
  apply complex_moment_transfer hp (fun i => a i y) u v
  intro t
  have ht := h (turn t • y)
  have he : ∀ i, realRows a i (turn t • y) = (turn t * a i y).re := by
    intro i
    change (a i (turn t • y)).re = _
    rw [map_smul, smul_eq_mul]
  simp_rw [he] at ht
  exact ht

/-- Section 6. Both relative bounds transfer without changing the weights,
so exact linear costs and support are unaffected. -/
theorem realRows_relative {p : ℝ} (hp : 0 ≤ p) (a : ι → E →ₗ[ℂ] ℂ)
    (w : ι → ℝ) (η : ℝ)
    (h : ∀ y, (1-η) * ∑ i, |realRows a i y| ^ p ≤ ∑ i, w i * |realRows a i y| ^ p ∧
      ∑ i, w i * |realRows a i y| ^ p ≤ (1+η) * ∑ i, |realRows a i y| ^ p)
    (y : E) :
    (1-η) * ∑ i, ‖a i y‖ ^ p ≤ ∑ i, w i * ‖a i y‖ ^ p ∧
    ∑ i, w i * ‖a i y‖ ^ p ≤ (1+η) * ∑ i, ‖a i y‖ ^ p := by
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply realRows_transfer hp a (fun _ => 1-η) w _ y
    intro x
    simpa only [Finset.mul_sum] using (h x).1
  · apply realRows_transfer hp a w (fun _ => 1+η) _ y
    intro x
    simpa only [Finset.mul_sum] using (h x).2

theorem realRows_dimension (E : Type*) [AddCommGroup E] [Module ℂ E]
    (C η σ p : ℝ) :
    C * η ^ (-2-σ) * (Module.finrank ℝ E : ℝ) ^ (p/2) =
    (C * (2 : ℝ) ^ (p/2)) * η ^ (-2-σ) * (Module.finrank ℂ E : ℝ) ^ (p/2) := by
  rw [finrank_real_of_complex, Nat.cast_mul, Nat.cast_ofNat,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)]
  ring

#print axioms realRows_transfer
#print axioms realRows_relative
#print axioms realRows_dimension

end
end PTCost


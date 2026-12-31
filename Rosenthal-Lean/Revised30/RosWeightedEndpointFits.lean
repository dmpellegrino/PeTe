import RosWeightedEndpointCritical
import RosWeightedAssembly
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

variable {K : Type} [RCLike K] [InnerProductSpace ℝ K]
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem endpoint_X_power_eq (hp : 2 < p.toReal) (w : ℝ) (hw : 0 ≤ w)
    (x : Fin n → K) :
    (X p (fun _ => w) x)^p.toReal = endpointXPower p.toReal w x := by
  have hp0 : 0 < p.toReal := by linarith
  have hA : 0 ≤ RosComplex.lp p x := norm_nonneg _
  let V := ∑ i, ‖x i‖^2
  have hV : 0 ≤ V := sum_nonneg fun i _ => sq_nonneg _
  have hsum : (∑ i, (w*‖x i‖)^2)=w^2*V := by
    unfold V
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hB : (Real.sqrt (w^2*V))^p.toReal = w^p.toReal*V^(p.toReal/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg (sq_nonneg w) hV),
      show (1/2:ℝ)*p.toReal=p.toReal/2 by ring,← endpoint_weighted_quadratic p.toReal w V hw hV]
  unfold X endpointXPower endpointPower
  rw [hsum]
  change (max (RosComplex.lp p x) (Real.sqrt (w^2*V)))^p.toReal = _
  rcases le_total (RosComplex.lp p x) (Real.sqrt (w^2*V)) with h|h
  · have hh := Real.rpow_le_rpow hA h hp0.le
    rw [lp_pow_general p hp0,hB] at hh
    rw [max_eq_right h,hB,max_eq_right hh]

  · have hh := Real.rpow_le_rpow (Real.sqrt_nonneg _) h hp0.le
    rw [lp_pow_general p hp0,hB] at hh
    rw [max_eq_left h,lp_pow_general p hp0,max_eq_left hh]


theorem endpoint_normalize_fits (hp : 2 < p.toReal) (w D : ℝ) (hw : 0 ≤ w) (hD : 0 ≤ D)
    (hf : Fits p (K:=K) (fun _ : Fin n => w) D N) :
    ∃ T : (Fin n → K) →ₗ[K] (Fin N → K), ∀ x,
      endpointXPower p.toReal w x ≤ endpointPower p.toReal (T x) ∧
      endpointPower p.toReal (T x) ≤ D^p.toReal*endpointXPower p.toReal w x := by
  obtain ⟨a,ha,T,hT⟩ := hf
  let S := ((a⁻¹:ℝ):K) • T
  have hscale (x : Fin n → K) : RosComplex.lp p (S x) = a⁻¹*RosComplex.lp p (T x) := by
    change ‖(WithLp.equiv p (Fin N → K)).symm (((a⁻¹:ℝ):K) • T x)‖ = _
    change ‖((a⁻¹:ℝ):K) • (WithLp.equiv p (Fin N → K)).symm (T x)‖ = _
    rw [norm_smul]
    simp [RosComplex.lp,abs_of_pos ha]
  refine ⟨S,?_⟩
  intro x
  have hX : 0 ≤ X p (fun _=>w) x := (norm_nonneg _).trans (le_max_left _ _)
  have hl : X p (fun _=>w) x ≤ RosComplex.lp p (S x) := by
    rw [hscale,le_inv_mul_iff₀ ha]
    exact (hT x).1
  have hu : RosComplex.lp p (S x) ≤ D*X p (fun _=>w) x := by
    rw [hscale,inv_mul_le_iff₀ ha]
    simpa [mul_assoc] using (hT x).2
  have hp0 : 0 < p.toReal := by linarith
  have hl' := Real.rpow_le_rpow hX hl hp0.le
  have hu' := Real.rpow_le_rpow (norm_nonneg _) hu hp0.le
  rw [endpoint_X_power_eq p hp w hw,lp_pow_general p hp0] at hl'
  change RosComplex.lp p (S x)^p.toReal ≤ (D*X p (fun _=>w) x)^p.toReal at hu'
  rw [Real.mul_rpow hD hX,endpoint_X_power_eq p hp w hw,lp_pow_general p hp0] at hu'
  exact ⟨hl',hu'⟩

theorem endpoint_critical_lower_fits (hp : 2 < p.toReal) (D : ℝ) (hD : 0 ≤ D)
    (hfits : ∀ n : ℕ, ∀ w : ℝ, 0 < w → w ≤ 1 →
      ∃ N : ℕ, Fits p (K:=K) (fun _ : Fin n=>w) D N) :
    (2:ℝ)^(1/p.toReal) ≤ D := by
  have h := endpoint_critical_lower (K:=K) p.toReal hp (D^p.toReal) (Real.rpow_nonneg hD _)
    (fun n w hw hw1 => by
      obtain ⟨N,hf⟩ := hfits n w hw hw1
      exact ⟨N,endpoint_normalize_fits p hp w D hw.le hD hf⟩)
  have hp0 : 0 < p.toReal := by linarith
  have h' := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) h (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul hD,show p.toReal*(1/p.toReal)=1 by field_simp,Real.rpow_one] at h'
  exact h'

#print axioms endpoint_X_power_eq
#print axioms endpoint_normalize_fits
#print axioms endpoint_critical_lower_fits
end
end RosWeighted

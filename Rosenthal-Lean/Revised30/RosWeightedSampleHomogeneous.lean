import RosWeightedSampleLinear
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {J M n : ℕ} {l : Fin J → ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem sample_homogeneous_error (hp : 2 < p.toReal) (w : Fin n → ℝ)
    (A : SamplingArray (M:=M) l K) (G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K))
    (beta δ : ℝ) (hδ : 0 ≤ δ)
    (hunit : ∀ x, X p w x ≤ 1 →
      |sampleMoment p.toReal A (G x)-beta*(listMoment 2 (G x))^(p.toReal/2)| ≤ δ) :
    ∀ x, |sampleMoment p.toReal A (G x)-beta*(listMoment 2 (G x))^(p.toReal/2)| ≤
      δ*(X p w x)^p.toReal := by
  intro x
  by_cases hx : X p w x = 0
  · have hx0 := X_eq_zero p w x hx
    subst x
    rw [map_zero,sampleMoment_zero _ (by linarith),listMoment_zero 2 (by norm_num)]
    have he : X p w (0 : Fin n → K) = 0 := by simp [X,RosComplex.lp]
    simp [he,Real.zero_rpow (show p.toReal/2 ≠ 0 by linarith),Real.zero_rpow (show p.toReal ≠ 0 by linarith)]
  · have hxpos : 0 < X p w x := lt_of_le_of_ne (X_nonneg p w x) (Ne.symm hx)
    let d : K := (X p w x : ℝ)
    have hd : ‖d‖ = X p w x := by simp [d,RCLike.norm_ofReal,abs_of_pos hxpos]
    have hd0 : d ≠ 0 := by intro h; rw [h,norm_zero] at hd; linarith
    let y := d⁻¹ • x
    have hy : X p w y = 1 := by
      rw [show y=d⁻¹ • x by rfl,X_smul,norm_inv,hd,inv_mul_cancel₀ hx]
    have hxy : x = d • y := by rw [show y=d⁻¹ • x by rfl,smul_smul,mul_inv_cancel₀ hd0,one_smul]
    have h := hunit y hy.le
    have hscale : (‖d‖^(2:ℝ)*listMoment 2 (G y))^(p.toReal/2) =
        ‖d‖^p.toReal*(listMoment 2 (G y))^(p.toReal/2) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (sample_listMoment_nonneg _ _),
        ← Real.rpow_mul (norm_nonneg _),show (2:ℝ)*(p.toReal/2)=p.toReal by ring]
    conv => lhs; rw [hxy,G.map_smul,sampleMoment_smul,listMoment_smul,hscale]
    rw [show ‖d‖^p.toReal*sampleMoment p.toReal A (G y) -
      beta*(‖d‖^p.toReal*listMoment 2 (G y)^(p.toReal/2)) =
      ‖d‖^p.toReal*(sampleMoment p.toReal A (G y)-beta*listMoment 2 (G y)^(p.toReal/2)) by ring,
      abs_mul,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),hd]
    exact (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hxpos.le _)).trans_eq (mul_comm _ _)

theorem sample_scaled_linear (hp : 2 < p.toReal) (hM : 0 < M) (beta : ℝ) (hbeta : 0 < beta)
    (A : SamplingArray (M:=M) l K) (G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K)) :
    ∃ S : (Fin n → K) →ₗ[K] (Fin M → K),
      ∀ x, RosComplex.lp p (S x)^p.toReal = sampleMoment p.toReal A (G x)/beta := by
  let c : ℝ := (beta*(M:ℝ))^(-1/p.toReal)
  let S := (c:K) • (sampleLinear A).comp G
  refine ⟨S,?_⟩
  intro x
  have hp0 : 0 < p.toReal := by linarith
  have hbm : 0 < beta*(M:ℝ) := by positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hbm _
  have hc' : c^p.toReal = (beta*(M:ℝ))⁻¹ := by
    unfold c
    rw [← Real.rpow_mul hbm.le,show (-1/p.toReal)*p.toReal = -1 by field_simp,
      Real.rpow_neg_one]
  rw [lp_pow_general p hp0]
  simp only [S,LinearMap.smul_apply,LinearMap.comp_apply,Pi.smul_apply,smul_eq_mul,norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [← mul_sum]
  simp only [RCLike.norm_ofReal,abs_of_pos hc,hc']
  unfold sampleMoment
  change (beta * (M:ℝ))⁻¹ * (∑ i, ‖sampleValue A (G x) i‖^p.toReal) = _
  field_simp <;> simp [mul_comm]

#print axioms sample_homogeneous_error
#print axioms sample_scaled_linear
end
end RosWeighted

import RosWeightedEndpointComplement
open Finset
namespace RosWeighted
noncomputable section

/-- The exponent arithmetic for the prescribed near-endpoint witnesses. -/
theorem endpoint_witness_scales (p t m c : ℝ) (hp : 2 < p) (ht : 2 ≤ t)
    (hm : t^(p/2+2) ≤ m) (hc : t*m/2 ≤ c) :
    let w := m^(-(1/2-1/p))
    let B := t^(p/2-1)
    w^2*(t^2)^(1-2/p) ≤ B⁻¹ ∧
    w^(-p)*c^(1-p/2) ≤ (2:ℝ)^(p/2-1)/B ∧
    B⁻¹ ≤ 1 ∧ (2:ℝ)^(p/2-1)/B ≤ 1 := by
  dsimp only
  let α := 1/2-1/p
  let q := p/2
  let B := t^(q-1)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hq : 1 < q := by dsimp [q]; linarith
  have hα : 0 < α := by
    dsimp [α]
    exact sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))
  have hm0 : 0 < m := (Real.rpow_pos_of_pos ht0 _).trans_le hm
  have hc0 : 0 < c := (by positivity : 0 < t*m/2).trans_le hc
  have hB : 0 < B := Real.rpow_pos_of_pos ht0 _
  have hB1 : 1 ≤ B := Real.one_le_rpow ht1 (by linarith)
  change (m^(-α))^2*(t^2)^(1-2/p) ≤ B⁻¹ ∧
    (m^(-α))^(-p)*c^(1-q) ≤ (2:ℝ)^(q-1)/B ∧ B⁻¹≤1 ∧ (2:ℝ)^(q-1)/B≤1
  refine ⟨?_,?_,(inv_le_one₀ hB).mpr hB1,?_⟩
  · rw [← Real.rpow_two (m^(-α)),← Real.rpow_mul hm0.le,
      ← Real.rpow_two t,← Real.rpow_mul ht0.le]
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos ht0 (p/2+2)) hm (show (-α)*2 ≤ 0 by linarith)
    have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg ht0.le (2*(1-2/p)))
    refine hh'.trans ?_
    rw [← Real.rpow_mul ht0.le,← Real.rpow_add ht0,show (p/2+2)*(-α*2)+2*(1-2/p)=-(q-1) by
      dsimp [α,q]; field_simp; ring]
    rw [Real.rpow_neg ht0.le]
  · rw [← Real.rpow_mul hm0.le,show -α*(-p)=q-1 by dsimp [α,q]; field_simp; ring]
    have hh := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (show 0 < t*m/2 by positivity) hc (show 1-q≤0 by linarith))
      (Real.rpow_nonneg hm0.le (q-1))
    apply hh.trans
    rw [Real.div_rpow (mul_nonneg ht0.le hm0.le) (by norm_num : 0 ≤ (2:ℝ)),
      Real.mul_rpow ht0.le hm0.le]
    have h1 : m^(q-1)*(t^(1-q)*m^(1-q)/(2:ℝ)^(1-q))=
        ((m^(q-1)*m^(1-q))*t^(1-q))/(2:ℝ)^(1-q) := by ring
    rw [h1,← Real.rpow_add hm0,show q-1+(1-q)=0 by ring,Real.rpow_zero,one_mul,
      show 1-q=-(q-1) by ring,Real.rpow_neg ht0.le,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ))]
    unfold B
    field_simp [(Real.rpow_pos_of_pos ht0 (q-1)).ne',(Real.rpow_pos_of_pos (by norm_num : 0 < (2:ℝ)) (q-1)).ne']
  · exact (div_le_one hB).mpr (Real.rpow_le_rpow (by norm_num) ht (by linarith))

theorem endpoint_convex_error (q e : ℝ) (hq : 1 ≤ q) (he : 0 ≤ e) (he1 : e ≤ 1) :
    (1+e)^q ≤ 1+((2:ℝ)^q-1)*e := by
  have h := (convexOn_rpow hq).2 (show (1:ℝ)∈Set.Ici 0 by norm_num)
    (show (2:ℝ)∈Set.Ici 0 by norm_num) (sub_nonneg.mpr he1) he
    (by ring : 1-e+e=1)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at h
  rw [show (1-e)+e*2=1+e by ring] at h
  linarith

theorem endpoint_mixed_scale (p B : ℝ) (hp : 2 < p) (hB : 1 ≤ B) :
    max (1+((2:ℝ)^(p/2-1)/B)) ((1+B⁻¹)^(p/2)) ≤
      1+((2:ℝ)^(p/2))/B := by
  have hB0 : 0 < B := by linarith
  have hcoef := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show p/2-1≤p/2 by linarith)
  have hh := div_le_div_of_nonneg_right hcoef hB0.le
  apply max_le
  · linarith
  · have h := endpoint_convex_error (p/2) B⁻¹ (by linarith) (inv_nonneg.mpr hB0.le) ((inv_le_one₀ hB0).mpr hB)
    apply h.trans
    have ht := inv_nonneg.mpr hB0.le
    have h2 := mul_le_mul_of_nonneg_right (sub_le_self ((2:ℝ)^(p/2)) (by norm_num : (0:ℝ)≤1)) ht
    simpa only [← div_eq_mul_inv] using add_le_add_left h2 1

#print axioms endpoint_witness_scales
#print axioms endpoint_mixed_scale
end
end RosWeighted

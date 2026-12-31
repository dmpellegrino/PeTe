import RosWeightedEndpointPartition
open Finset
namespace RosWeighted
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : Type}
  [RCLike K] [InnerProductSpace ℝ K]

def endpointDefectConstant (p : ℝ) := (2:ℝ)^p/((2:ℝ)^(p/2)-2)

theorem endpointDefectConstant_pos {p : ℝ} (hp : 2 < p) : 0 < endpointDefectConstant p := by
  unfold endpointDefectConstant
  apply div_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (show 1<p/2 by linarith)
  rw [Real.rpow_one] at h
  exact sub_pos.mpr h

theorem endpoint_middle_dual (p A : ℝ) (hp : 2 < p) (hA : 0 ≤ A)
    (T : (I → K) →ₗ[K] (J → K)) (j : J)
    (S : Finset I) (i : I) (hi : i∈ S)
    (hmax : ∀ k∈S, ‖endpointRow T j k‖ ≤ ‖endpointRow T j i‖)
    (hl : ∀ x : I → K, endpointPower p x ≤ endpointPower p (T x))
    (hu : ∀ x : I → K, (∀ k∉ S, x k=0) → endpointPower p (T x) ≤ (1+A)*endpointPower p x) :
    (∑ k∈ S.erase i, ‖endpointRow T j k‖^(p/(p-1)))^(p-1) ≤ endpointDefectConstant p*A := by
  classical
  let a := fun k => ‖endpointRow T j k‖^(p/(p-1))
  have ha0 (k : I) : 0 ≤ a k := Real.rpow_nonneg (norm_nonneg _) _
  have ha (k : I) (hk : k∈S) : 0 ≤ a k ∧ a k ≤ a i :=
    ⟨ha0 k,Real.rpow_le_rpow (norm_nonneg _) (hmax k hk) (div_nonneg (by linarith) (by linarith))⟩
  obtain ⟨U,V,hdis,hun,hbal⟩ := endpoint_remove_largest_bound S a i hi ha
  have hpair := endpoint_row_pair_defect p A hp hA T j U V hdis hl (by simpa only [hun] using hu)
  let m := min (∑ k∈ U, a k) (∑ k∈ V, a k)
  have hm : 0 ≤ m := le_min (sum_nonneg fun k _=>ha0 k) (sum_nonneg fun k _=>ha0 k)
  have hp0 : 0 < p-1 := by linarith
  have hmPow : m^(p-1) = min ((∑ k∈ U, a k)^(p-1)) ((∑ k∈ V, a k)^(p-1)) := by
    unfold m
    rcases le_total (∑ k∈ U, a k) (∑ k∈ V, a k) with h|h
    · rw [min_eq_left h,min_eq_left (Real.rpow_le_rpow (sum_nonneg fun k _=>ha0 k) h hp0.le)]
    · rw [min_eq_right h,min_eq_right (Real.rpow_le_rpow (sum_nonneg fun k _=>ha0 k) h hp0.le)]
  change ((2:ℝ)^(p/2)-2)*min ((∑ k∈ U, a k)^(p-1)) ((∑ k∈ V, a k)^(p-1)) ≤ 2*A at hpair
  rw [← hmPow] at hpair
  have hden : 0 < (2:ℝ)^(p/2)-2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (show 1<p/2 by linarith)
    rw [Real.rpow_one] at h
    exact sub_pos.mpr h
  have hmBound := (le_div_iff₀ hden).mpr (by linarith : m^(p-1)*((2:ℝ)^(p/2)-2)≤2*A)
  have h := Real.rpow_le_rpow (sum_nonneg fun k _=>ha0 k) hbal hp0.le
  change (∑ k∈ S.erase i, a k)^(p-1) ≤ (2*m)^(p-1) at h
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hm] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hmBound (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)).trans_eq ?_)
  unfold endpointDefectConstant
  rw [show (2:ℝ)^p = (2:ℝ)^(p-1)*2 by rw [← Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]; congr 1; ring]
  ring

theorem endpoint_middle_power (p A : ℝ) (hp : 2 < p) (hA : 0 ≤ A)
    (T : (I → K) →ₗ[K] (J → K)) (j : J)
    (S : Finset I) (i : I) (hi : i∈ S)
    (hmax : ∀ k∈S, ‖endpointRow T j k‖ ≤ ‖endpointRow T j i‖)
    (hl : ∀ x : I → K, endpointPower p x ≤ endpointPower p (T x))
    (hu : ∀ x : I → K, (∀ k∉ S, x k=0) → endpointPower p (T x) ≤ (1+A)*endpointPower p x) :
    (∑ k∈ S.erase i, ‖endpointRow T j k‖^2)^(p/2) ≤
      (endpointDefectConstant p*A)^(1/2:ℝ)*(∑ k∈ S.erase i, ‖endpointRow T j k‖^p)^(1/2:ℝ) := by
  exact endpoint_middle_interpolation p A (endpointDefectConstant p) hp hA
    (endpointDefectConstant_pos hp).le _ _ (fun k _ => norm_nonneg _)
    (endpoint_middle_dual p A hp hA T j S i hi hmax hl hu)

#print axioms endpoint_middle_dual
#print axioms endpoint_middle_power
end
end RosWeighted

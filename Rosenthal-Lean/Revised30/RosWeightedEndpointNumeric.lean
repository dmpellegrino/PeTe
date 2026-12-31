import RosWeightedEndpointSparse
open Finset
namespace RosWeighted
noncomputable section

theorem endpoint_numeric_lower (C n B H N : ℝ)
    (hC : 0 < C) (hn : 0 < n) (hB : 0 < B) (hBlarge : 2*C ≤ B)
    (hH : B⁻¹ ≤ H) (hN : 0 ≤ N)
    (h : n*B ≤ C*(n+Real.sqrt (H*n*N)+N/B^2)) :
    n*B^2 ≤ max (16*C^2) (4*C)*H*N := by
  have hH0 : 0 < H := (inv_pos.mpr hB).trans_le hH
  have hA : n*B/2 ≤ C*(Real.sqrt (H*n*N)+N/B^2) := by
    have hh := mul_le_mul_of_nonneg_right hBlarge hn.le
    nlinarith
  have hcase : n*B/4 ≤ C*Real.sqrt (H*n*N) ∨ n*B/4 ≤ C*N/B^2 := by
    by_contra! hno
    obtain ⟨h1,h2⟩ := hno
    rw [mul_add,← mul_div_assoc] at hA
    linarith
  have hX : 0 ≤ H*N := mul_nonneg hH0.le hN
  rcases hcase with h1|h2
  · have hsq := pow_le_pow_left₀ (show 0 ≤ n*B/4 by positivity) h1 2
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ H*n*N)] at hsq
    have hnpos : 0 < n := hn
    have htmp : n*B^2*n ≤ (16*C^2*H*N)*n := by nlinarith
    have hh := (mul_le_mul_right hnpos).mp htmp
    exact hh.trans (by
      have ht := mul_le_mul_of_nonneg_right (le_max_left (16*C^2) (4*C)) hX
      nlinarith)
  · have hh := (le_div_iff₀ (by positivity : 0 < B^2)).mp h2
    have hBH : 1 ≤ B*H := by
      have ht := mul_le_mul_of_nonneg_left hH hB.le
      rw [mul_inv_cancel₀ hB.ne'] at ht
      exact ht
    have ht := mul_le_mul_of_nonneg_right hh hH0.le
    have ht' := mul_le_mul_of_nonneg_left hBH (show 0 ≤ n*B^2/4 by positivity)
    have hfinal : n*B^2 ≤ 4*C*H*N := by nlinarith
    exact hfinal.trans (by
      have ht := mul_le_mul_of_nonneg_right (le_max_right (16*C^2) (4*C)) hX
      nlinarith)

/-- The algebraic endpoint upper bound has nonzero slack at every finite
operator norm ratio b, even when that ratio is very large. -/
theorem endpoint_slack (A B b : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : 1 ≤ b) (hBA : B ≤ b*A) :
      max A B ≤ A+(1-b⁻¹)*B ∧ A+(1-b⁻¹)*B ≤ 2*max A B := by
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ ≤ 1 := (inv_le_one₀ hb0).mpr hb
  have hbi0 : 0 ≤ b⁻¹ := (inv_pos.mpr hb0).le
  constructor
  · apply max_le
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hbi) hB)
    · have h := mul_le_mul_of_nonneg_left hBA hbi0
      rw [← mul_assoc,inv_mul_cancel₀ hb0.ne',one_mul] at h
      nlinarith
  · have h1 := mul_le_mul_of_nonneg_right (show 1-b⁻¹ ≤ 1 by linarith) hB
    nlinarith [le_max_left A B,le_max_right A B]

theorem endpoint_slack_embedding (A B b U : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : 1 < b) (hBA : B ≤ b*A) (hl : B ≤ U) (hu : U ≤ (1-b⁻¹)⁻¹*B) :
      max A B ≤ A+(1-b⁻¹)*U ∧ A+(1-b⁻¹)*U ≤ 2*max A B := by
  have hb0 : 0 < b := by linarith
  have hbi : b⁻¹ < 1 := (inv_lt_one₀ hb0).mpr hb
  have hpos : 0 < 1-b⁻¹ := sub_pos.mpr hbi
  constructor
  · exact (endpoint_slack A B b hA hB hb.le hBA).1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hl hpos.le) A)
  · have h := mul_le_mul_of_nonneg_left hu hpos.le
    rw [← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul] at h
    linarith [le_max_left A B,le_max_right A B]

#print axioms endpoint_numeric_lower
#print axioms endpoint_slack
#print axioms endpoint_slack_embedding
end
end RosWeighted

import RosWeightedLargeDistJoin
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem large_dist_two_power (q : ℝ) (hq : 1 ≤ q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^q ≤ (2:ℝ)^(q-1)*(a^q+b^q) := by
  let f : Fin 2 → ℝ := fun i => if i=0 then a else b
  have hh := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (univ : Finset (Fin 2))
    (f:=f) hq (fun i _ => by unfold f; split <;> assumption)
  simpa [Fin.sum_univ_two,f] using hh

theorem large_dist_numeric (p : ℝ) (hp : 2 < p) (C t a b c U V : ℝ)
    (hC : 0 ≤ C) (ht : 1 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hU1 : a ≤ U) (hU2 : c^(p/2)/t^p ≤ U)
    (hU3 : U ≤ (2:ℝ)^p*max a (c^(p/2)/t^p))
    (hV1 : b^(p/2)/t^p ≤ V) (hV2 : V ≤ C*b^(p/2)) :
    let Q := max a ((b+c)^(p/2))
    Q/((2:ℝ)^(p/2-1)*t^p) ≤ U+V ∧
      U+V ≤ ((2:ℝ)^p+C)*Q := by
  intro Q
  have ht0 : 0 < t := by linarith
  have htp : 0 < t^p := Real.rpow_pos_of_pos ht0 _
  have ht1 : 1 ≤ t^p := Real.one_le_rpow ht (by linarith)
  have h2p : 0 < (2:ℝ)^(p/2-1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2p1 : 1 ≤ (2:ℝ)^(p/2-1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hQ0 : 0 ≤ Q := ha.trans (le_max_left _ _)
  have hV0 : 0 ≤ V := (div_nonneg (Real.rpow_nonneg hb _) htp.le).trans hV1
  constructor
  · apply (div_le_iff₀ (mul_pos h2p htp)).2
    change max a ((b+c)^(p/2)) ≤ _
    apply max_le
    · have h1 : 1 ≤ (2:ℝ)^(p/2-1)*t^p := one_le_mul_of_one_le_of_one_le h2p1 ht1
      exact hU1.trans ((le_add_of_nonneg_right hV0).trans (le_mul_of_one_le_right
        (ha.trans (hU1.trans (le_add_of_nonneg_right hV0))) h1))
    · have hB := large_dist_two_power (p/2) (by linarith) hb hc
      have h1 := (div_le_iff₀ htp).1 hU2
      have h2 := (div_le_iff₀ htp).1 hV1
      exact hB.trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) h2p.le])
  · have hcQ : c^(p/2) ≤ Q := (Real.rpow_le_rpow hc (by linarith : c≤b+c) (by linarith : 0≤p/2)).trans (le_max_right _ _)
    have hbQ : b^(p/2) ≤ Q := (Real.rpow_le_rpow hb (by linarith : b≤b+c) (by linarith : 0≤p/2)).trans (le_max_right _ _)
    have hU : U ≤ (2:ℝ)^p*Q := hU3.trans (mul_le_mul_of_nonneg_left
      (max_le (le_max_left _ _) ((div_le_self (Real.rpow_nonneg hc _) ht1).trans hcQ))
      (Real.rpow_nonneg (by norm_num) _))
    have hV := hV2.trans (mul_le_mul_of_nonneg_left hbQ hC)
    nlinarith

#print axioms large_dist_two_power
#print axioms large_dist_numeric
end
end RosWeighted

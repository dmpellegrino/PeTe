import RosWeightedPhaseVariance
open Finset
namespace RosWeighted
noncomputable section

theorem endpoint_rpow_defect {q a b : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2^q-2)*(min a b)^q ≤ (a+b)^q-a^q-b^q := by
  wlog hab : b ≤ a generalizing a b
  · simpa [min_comm, add_comm, sub_sub] using (this (a:=b) (b:=a) hb ha (le_of_not_ge hab))
  rw [min_eq_right hab]
  by_cases hz : a=0
  · have hbz : b=0 := by linarith
    simp [hz,hbz,Real.zero_rpow (by linarith : q ≠ 0)]
  have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
  let t := b/a
  have ht0 : 0 ≤ t := div_nonneg hb ha
  have ht1 : t ≤ 1 := (div_le_one ha0).mpr hab
  have h1 : t*b+(1-t)*(a+b)=a := by dsimp [t]; field_simp; ring
  have h2 : (1-t)*b+t*(a+b)=2*b := by dsimp [t]; field_simp; ring
  have hconv := convexOn_rpow hq
  have h3 := hconv.2 (show b ∈ Set.Ici 0 from hb) (show a+b ∈ Set.Ici 0 from add_nonneg ha hb)
    ht0 (sub_nonneg.mpr ht1) (by ring : t+(1-t)=1)
  have h4 := hconv.2 (show b ∈ Set.Ici 0 from hb) (show a+b ∈ Set.Ici 0 from add_nonneg ha hb)
    (sub_nonneg.mpr ht1) ht0 (by ring : (1-t)+t=1)
  simp only [smul_eq_mul,h1] at h3
  simp only [smul_eq_mul,h2] at h4
  rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hb] at h4
  nlinarith

theorem endpoint_scalar_defect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ) (hp : 2 ≤ p) (u v : E) :
    (2^(p/2)-2)*min (‖u‖^p) (‖v‖^p) ≤
      (‖u+v‖^p+‖u-v‖^p)/2-‖u‖^p-‖v‖^p := by
  have hconv := convexOn_rpow (show 1 ≤ p/2 by linarith)
  have hj := hconv.2 (show ‖u+v‖^2 ∈ Set.Ici (0:ℝ) from show 0 ≤ ‖u+v‖^2 from sq_nonneg _) 
    (show ‖u-v‖^2 ∈ Set.Ici (0:ℝ) from show 0 ≤ ‖u-v‖^2 from sq_nonneg _) (by norm_num : 0 ≤ (1/2:ℝ))
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at hj
  have he : (1/2:ℝ)*‖u+v‖^2+1/2*‖u-v‖^2=‖u‖^2+‖v‖^2 := by
    have h := parallelogram_law_with_norm ℝ u v
    linarith
  have hpow (x : E) : (‖x‖^2)^(p/2)=‖x‖^p := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x), show (2:ℝ)*(p/2)=p by ring]
  rw [he,hpow,hpow] at hj
  have hh := endpoint_rpow_defect (q := p/2) (a := ‖u‖^2) (b := ‖v‖^2)
    (by linarith) (sq_nonneg _) (sq_nonneg _)
  have hm : (min (‖u‖^2) (‖v‖^2))^(p/2)=min (‖u‖^p) (‖v‖^p) := by
    rcases le_total (‖u‖^2) (‖v‖^2) with h|h
    · have hh := Real.rpow_le_rpow (sq_nonneg ‖u‖) h (show 0 ≤ p/2 by linarith)
      rw [hpow,hpow] at hh
      rw [min_eq_left h,hpow,min_eq_left hh]
    · have hh := Real.rpow_le_rpow (sq_nonneg ‖v‖) h (show 0 ≤ p/2 by linarith)
      rw [hpow,hpow] at hh
      rw [min_eq_right h,hpow,min_eq_right hh]
  rw [hm,hpow,hpow] at hh
  linarith

#print axioms endpoint_rpow_defect
#print axioms endpoint_scalar_defect
end
end RosWeighted

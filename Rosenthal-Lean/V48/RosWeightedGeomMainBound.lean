import RosWeightedSectionDim
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def geomR {n : ℕ} (w : Fin n → ℝ) : ℝ := (n:ℝ)^(2/p.toReal)+∑ i, (w i)^2
theorem geomR_conditions (hp : 2 < p.toReal) {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) :
    1 ≤ geomR p w ∧ (∑ i, (w i)^2) ≤ geomR p w ∧ (n:ℝ) ≤ (geomR p w)^(p.toReal/2) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hS : 0 ≤ ∑ i, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 1 ≤ (n:ℝ)^(2/p.toReal) := Real.one_le_rpow hn1 (by positivity)
  unfold geomR
  refine ⟨by linarith,by linarith,?_⟩
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn0 (2/p.toReal))
    (le_add_of_nonneg_right hS : (n:ℝ)^(2/p.toReal) ≤ _)
    (show 0 ≤ p.toReal/2 by linarith)
  rw [← Real.rpow_mul hn0,show 2/p.toReal*(p.toReal/2)=1 by field_simp,Real.rpow_one] at hh
  exact hh
theorem geom_dist_two (hp : 2 < p.toReal) : (2:ℝ)^(1/p.toReal) < 2 := by
  calc
    _ < (2:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      ((div_lt_iff₀ (by linarith : 0 < p.toReal)).2 (by linarith))
    _ = _ := Real.rpow_one _
theorem geom_m2_bound (hp : 2 < p.toReal) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (n : ℕ), 0 < n → ∀ (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      ∃ N : ℕ, minDimX p ℝ w 2 = (N : WithTop ℕ) ∧
        Fits p (K:=ℝ) w 2 N ∧ (sectionDim p w : ℝ)^(p.toReal/2) ≤ C*N ∧
        (N:ℝ) ≤ B*min ((n:ℝ)^(p.toReal/2)) ((geomR p w)^(p.toReal^2/(p.toReal+2))) := by
  obtain ⟨C,hC,hlo⟩ := geom_section_embedding_lower p hp
  obtain ⟨c,hc,h⟩ := RosenthalV48TheoremA_minimum p hp
  let eps := 2-(2:ℝ)^(1/p.toReal)
  have heps : 0 < eps := sub_pos.mpr (geom_dist_two p hp)
  obtain ⟨B,hB,hu⟩ := h eps heps
  let M := 2+(2:ℝ)^(p.toReal/2)
  refine ⟨C,B*M,hC,by dsimp [M]; positivity,?_⟩
  intro n hn w hw hw1 hm
  obtain ⟨N,hN,hfit,_,hup⟩ := ((hu n hn w hw hw1 hm).1 2 (by dsimp [eps]; linarith)).1
  obtain ⟨V,hV⟩ := sectionDim_attained p w
  have ⟨hR,hS,hnR⟩ := geomR_conditions p hp hn w
  have hF := (F_antitone_distortion p hp w hw (by norm_num : 0 < (1:ℝ)) (by norm_num : (1:ℝ) ≤ 2)).trans
      (F_geom_min p hp w hw hm (geomR p w) hR hS hnR hn)
  refine ⟨N,hN,hfit,hlo (sectionDim p w) n N w V hV hfit,?_⟩
  exact hup.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF hB.le)
#print axioms geomR_conditions
#print axioms geom_m2_bound
end
end RosWeighted

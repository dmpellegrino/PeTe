import RosWeightedSectionSplit
open Finset
namespace RosWeighted
noncomputable section

/-- An additive deviation of order R^(p/2) has failure probability exp(-c R),
whenever R is at least n^(2/p). This includes the weighted-dominant regime. -/
theorem section_p_scaled_concentration (p δ : ℝ) (hp : 2 < p) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k L : ℕ) (hL : 0 < L) (u : Fin k → ℝ) (R : ℝ),
      ∑ i, u i^2 ≤ 1 → 1 ≤ R → (L:ℝ) ≤ R^(p/2) →
      (RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        sectionRowMean p u*(L:ℝ) + δ*R^(p/2) ≤ ∑ s, |RosKh.S u (ω s)|^p) ≤ Real.exp (-c*R)) ∧
      (RosUnion.mass (univ.filter fun ω : Fin L → (Fin k → Bool) =>
        (∑ s, |RosKh.S u (ω s)|^p) ≤ sectionRowMean p u*(L:ℝ) - δ*R^(p/2)) ≤ Real.exp (-c*R)) := by
  classical
  obtain ⟨C,hC,hup⟩ := section_p_upper_concentration p hp
  obtain ⟨D,hD,hlo⟩ := section_p_lower_concentration p (by linarith)
  obtain ⟨A,hA,hmean⟩ := section_row_mean_bound p (by linarith)
  let M := A+δ+1
  have hM : 1 ≤ M := by dsimp [M]; linarith
  let b := min (δ/(2*(C+D))) (M^(2/p-1)/16)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbCD : (C+D)*b ≤ δ/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2*(C+D))).1 (min_le_left (δ/(2*(C+D))) (M^(2/p-1)/16))
    dsimp [b]; linarith
  refine ⟨b*δ/2,by positivity,?_⟩
  intro k L hL u R hu hR hLR
  have hLp : 0 < (L:ℝ) := by exact_mod_cast hL
  have hRp : 0 < R := by linarith
  let V := R^(p/2)
  let H := M*V
  let t := b*R^(1-p/2)
  let d := δ*V/(L:ℝ)
  have hV : 0 < V := by dsimp [V]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have htd : t ≤ b := by
    have hh := Real.rpow_le_one_of_one_le_of_nonpos hR (show 1-p/2 ≤ 0 by linarith)
    exact (mul_le_mul_of_nonneg_left hh hb.le).trans_eq (by simp)
  have htH : t ≤ H^(2/p-1)/16 := by
    dsimp [t,H,V]
    rw [Real.mul_rpow (by linarith : 0 ≤ M) hV.le,← Real.rpow_mul hRp.le,
      show p/2*(2/p-1)=1-p/2 by field_simp; ring]
    calc
      _ ≤ (M^(2/p-1)/16)*R^(1-p/2) := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hRp.le _)
      _ = _ := by ring
  have hDL : d*(L:ℝ) = δ*V := by dsimp [d]; field_simp
  have hthreshold : (sectionRowMean p u+d)*(L:ℝ) ≤ H := by
    rw [add_mul,hDL]
    have hm := hmean k u hu
    have hμ : 0 ≤ sectionRowMean p u := by unfold sectionRowMean finiteMean; positivity
    have hh := mul_le_mul hm hLR hLp.le hA.le
    dsimp [H,M]; nlinarith
  have htV : t*V = b*R := by
    dsimp [t,V]
    rw [mul_assoc,← Real.rpow_add hRp,show 1-p/2+p/2=1 by ring,Real.rpow_one]
  have hquadC : (L:ℝ)*C*t^2 ≤ (δ/2)*b*R := by
    have htC : C*t ≤ δ/2 := by nlinarith [mul_le_mul_of_nonneg_left htd hC.le,mul_nonneg hD.le hb.le,hbCD]
    have h1 := mul_le_mul_of_nonneg_right htC ht.le
    have h2 := mul_le_mul_of_nonneg_left hLR (show 0 ≤ (δ/2)*t by positivity)
    have h3 := congrArg (fun z : ℝ => (δ/2)*z) htV
    change (δ/2)*(t*V) = (δ/2)*(b*R) at h3
    change (δ/2)*t*(L:ℝ) ≤ (δ/2)*t*V at h2
    nlinarith only [mul_le_mul_of_nonneg_left h1 hLp.le,h2,h3]
  have hquadD : (L:ℝ)*D*t^2 ≤ (δ/2)*b*R := by
    have htD : D*t ≤ δ/2 := by nlinarith [mul_le_mul_of_nonneg_left htd hD.le,mul_nonneg hC.le hb.le,hbCD]
    have h1 := mul_le_mul_of_nonneg_right htD ht.le
    have h2 := mul_le_mul_of_nonneg_left hLR (show 0 ≤ (δ/2)*t by positivity)
    have h3 := congrArg (fun z : ℝ => (δ/2)*z) htV
    change (δ/2)*(t*V) = (δ/2)*(b*R) at h3
    change (δ/2)*t*(L:ℝ) ≤ (δ/2)*t*V at h2
    nlinarith only [mul_le_mul_of_nonneg_left h1 hLp.le,h2,h3]
  have hUP := hup k L u d H t hu hd hH ht htH hthreshold
  have hLO := hlo k L u d t hu hd ht
  rw [add_mul,hDL] at hUP
  rw [sub_mul,hDL] at hLO
  have hlinear : (L:ℝ)*t*d = δ*b*R := by
    calc
      _ = t*(d*(L:ℝ)) := by ring
      _ = δ*(t*V) := by rw [hDL]; ring
      _ = _ := by rw [htV]; ring
  exact ⟨hUP.trans (Real.exp_le_exp.mpr (by nlinarith only [hlinear,hquadC])),hLO.trans (Real.exp_le_exp.mpr (by nlinarith only [hlinear,hquadD]))⟩

#print axioms section_p_scaled_concentration
end
end RosWeighted

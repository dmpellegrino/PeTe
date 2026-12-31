import RosWeightedGeomMainBound
import RosWeightedGeomSharpFinal
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
def GeomSharpAt (n : ℕ) (R target L U : ℝ) : Prop :=
  ∃ (w : Fin n → ℝ) (N : ℕ), (∀ i,0 ≤ w i) ∧ (∀ i,w i ≤ 1) ∧ Antitone w ∧
    R ≤ geomR p w ∧ geomR p w ≤ 3*R ∧ minDimX p ℝ w 2 = (N : WithTop ℕ) ∧
    Fits p (K:=ℝ) w 2 N ∧ target ≤ L*N ∧ (N:ℝ) ≤ U*target
theorem geomSharp_minimum (hp : 2 < p.toReal) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ (n : ℕ), 0 < n → ∀ R : ℝ,
      (n:ℝ)^(2/p.toReal) ≤ R → R ≤ n →
      GeomSharpAt p n R (R^(p.toReal/2)) L U ∧
      GeomSharpAt p n R (min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2)))) L U := by
  obtain ⟨c,hc,h⟩ := RosenthalV48TheoremA_minimum p hp
  let eps := 2-(2:ℝ)^(1/p.toReal)
  have heps : 0 < eps := sub_pos.mpr (geom_dist_two p hp)
  obtain ⟨B,hB,hu⟩ := h eps heps
  let L := (2:ℝ)^(3*p.toReal)/c
  let U := B*(2+(2:ℝ)^(p.toReal/2))
  refine ⟨L,U,by dsimp [L]; positivity,by dsimp [U]; positivity,?_⟩
  intro n hn R hR hRn
  have hR0 : 0 ≤ R := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hR
  have hcommon (w : Fin n → ℝ) (hw : ∀ i,0 ≤ w i) (hw1 : ∀ i,w i ≤ 1) (hm : Antitone w)
      (target : ℝ) (ht : 0 ≤ target) (hRg : R ≤ geomR p w) (hgR : geomR p w ≤ 3*R)
      (hlo : target ≤ (2:ℝ)^(3*p.toReal)*F p w 2)
      (hup : F p w 2 ≤ (2+(2:ℝ)^(p.toReal/2))*target) :
      GeomSharpAt p n R target L U := by
    obtain ⟨N,hN,hfits,hNlo,hNup⟩ := ((hu n hn w hw hw1 hm).1 2 (by dsimp [eps]; linarith)).1
    refine ⟨w,N,hw,hw1,hm,hRg,hgR,hN,hfits,?_,?_⟩
    · have hf : F p w 2 ≤ (N:ℝ)/c := (le_div_iff₀ hc).2 (by simpa [mul_comm] using hNlo)
      exact hlo.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by dsimp [L]; ring))
    · exact hNup.trans ((mul_le_mul_of_nonneg_left hup hB.le).trans_eq (by dsimp [U]; ring))
  obtain ⟨⟨w,hw,hw1,hm,hRg,hgR,hlo,hup⟩,⟨v,hv,hv1,hmv,hRv,hvR,hvl,hvu⟩⟩ :=
    geomSharp_extremes_two p hp n hn R hR hRn
  have ht : (2:ℝ)^(3*p.toReal-1) ≤ (2:ℝ)^(3*p.toReal) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hFw : 0 ≤ F p w 2 := (Nat.cast_nonneg n).trans (F_nonneg p w hw 2 (by norm_num))
  constructor
  · exact hcommon w hw hw1 hm _ (Real.rpow_nonneg hR0 _) hRg hgR
      (hlo.trans (mul_le_mul_of_nonneg_right ht hFw))
      (hup.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR0 _)))
  · exact hcommon v hv hv1 hmv _ (le_min (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hR0 _)) hRv
      (by change (n:ℝ)^(2/p.toReal)+∑ i,(v i)^2 ≤ 3*R; linarith) hvl hvu
#print axioms geomSharp_minimum
end
end RosWeighted

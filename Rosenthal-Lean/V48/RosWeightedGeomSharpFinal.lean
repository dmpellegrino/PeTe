import RosWeightedGeomSharpHigh
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]

theorem geomSharp_F_two_le_one (hp : 2<p.toReal) {n : ℕ} (w : Fin n→ℝ) (hw : ∀ i, 0≤w i) :
    F p w 2≤F p w 1 := by
  obtain ⟨k,hk⟩ := F_attained p w 1
  have h := F_le_cutoff p w 2 k
  rw [hk]
  refine h.trans ?_
  unfold costAt
  simp only [Real.one_rpow,div_one]
  have hhead : 1≤(2:ℝ)^p.toReal := Real.one_le_rpow (by norm_num) (by linarith)
  have htail : 1≤(2:ℝ)^(2*p.toReal) := Real.one_le_rpow (by norm_num) (by linarith)
  have hA : 0≤(k.val:ℝ)^(p.toReal/2) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0≤(∑ i, if k.val≤ i.val then (w i)^(2*p.toReal/(p.toReal-1)) else 0)^(p.toReal-1) := by
    apply Real.rpow_nonneg
    exact sum_nonneg fun i _=>by split <;> first | exact Real.rpow_nonneg (hw i) _ | exact le_rfl
  have hh := add_le_add (div_le_self hA hhead) (div_le_self hB htail)
  linarith

/-- Both extremes at distortion two, with concrete weight families and
the correct proxy for Euclidean section size. -/
theorem geomSharp_extremes_two (hp : 2<p.toReal) (n : ℕ) (hn : 0<n)
    (R : ℝ) (hR : (n:ℝ)^(2/p.toReal)≤R) (hRn : R≤n) :
    (∃ w : Fin n→ℝ,
      (∀ i, 0≤w i) ∧ (∀ i, w i≤1) ∧ Antitone w ∧
      R≤(n:ℝ)^(2/p.toReal)+∑ i,(w i)^2 ∧
      (n:ℝ)^(2/p.toReal)+(∑ i,(w i)^2)≤3*R ∧
      R^(p.toReal/2) ≤ (2:ℝ)^(3*p.toReal-1)*F p w 2 ∧
      F p w 2≤(1+(2:ℝ)^(p.toReal/2))*R^(p.toReal/2)) ∧
    (∃ w : Fin n→ℝ,
      (∀ i, 0≤w i) ∧ (∀ i, w i≤1) ∧ Antitone w ∧
      R≤(n:ℝ)^(2/p.toReal)+∑ i,(w i)^2 ∧
      (n:ℝ)^(2/p.toReal)+(∑ i,(w i)^2)≤2*R ∧
      min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2))) ≤
        (2:ℝ)^(3*p.toReal)*F p w 2 ∧
      F p w 2≤(2+(2:ℝ)^(p.toReal/2))*min ((n:ℝ)^(p.toReal/2)) (R^(p.toReal^2/(p.toReal+2)))) := by
  obtain ⟨wl,hw,hw1,hm,hRl,hlR,hFl,hFu⟩ := geomSharp_low p hp n hn R hR hRn
  obtain ⟨wh,hw',hw1',hm',hRh,hFh,hFu'⟩ := geomSharp_high p hp n hn R hR hRn
  have hn0 : 0≤(n:ℝ)^(2/p.toReal) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  constructor
  · refine ⟨wl,hw,hw1,hm,by linarith,by linarith,?_,(geomSharp_F_two_le_one p hp wl hw).trans hFu⟩
    have hh := F_one_at_bounded p hp wl hw 2 2 (by norm_num) le_rfl
    refine hFl.trans ((mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_)
    rw [← mul_assoc,← Real.rpow_add (by norm_num : 0<(2:ℝ)),show p.toReal-1+2*p.toReal=3*p.toReal-1 by ring]
  · refine ⟨wh,hw',hw1',hm',by linarith,by linarith,?_,(geomSharp_F_two_le_one p hp wh hw').trans hFu'⟩
    have hh := F_one_at_bounded p hp wh hw' 2 2 (by norm_num) le_rfl
    refine hFh.trans ((mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_)
    rw [← mul_assoc,← Real.rpow_add (by norm_num : 0<(2:ℝ)),show p.toReal+2*p.toReal=3*p.toReal by ring]

#print axioms geomSharp_extremes_two
end
end RosWeighted

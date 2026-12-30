import JointTail
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {p s d : ℝ}

abbrev DiskHilbert (n : ℕ) (p : ℝ) := Lp ℂ 2 (bergmanLaw n p)

theorem bergman_tail (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    (P B : Fin n → DiskHilbert n p →L[ℝ] DiskHilbert n p)
    (ho : ∀ i, OrderedStep (P i) (B i))
    (hpp : ∀ i j, i ≠ j → Commute (P i) (P j))
    (hbb : ∀ i j, i ≠ j → Commute (B i) (B j))
    (hbp : ∀ i j, i ≠ j → Commute (B i) (P j))
    (he : ∀ i j, i ≠ j → ∀ y : DiskHilbert n p,
      coordEnergy p s j (P i y) ≤ coordEnergy p s j y)
    (G : DiskHilbert n p) :
    spinEnergy p s G ≤ (1+d)*(⟪G,G-chain B (List.finRange n) G⟫ +
      ((List.finRange n).map fun i => ⟪G,(B i-P i) G⟫).sum) +
      (1+d⁻¹)*∑ j, coordEnergy p s j (P j G) := by
  letI := bergman_law_probability n hp
  let Y := chain P (List.finRange n) G
  apply joint_tail P B ho hpp hbb hbp (fun j y => coordEnergy p s j y)
    he (List.finRange n) (List.nodup_finRange n) (by simp) G hd
  have h := raw_disk_split hp hs hd (Lp.stronglyMeasurable G).measurable
    (Lp.stronglyMeasurable Y).measurable
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G))
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Y)).mp (Lp.memLp Y))
  have e : ‖G-Y‖^2 = ∫ y, ‖G y-Y y‖^2 ∂bergmanLaw n p := by
    rw [lp_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub G Y] with y hy
    rw [hy,Pi.sub_apply]
  rw [← e] at h
  exact h

#print axioms bergman_tail
end Helson

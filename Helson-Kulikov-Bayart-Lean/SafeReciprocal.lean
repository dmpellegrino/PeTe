import FluxGeometry
noncomputable section
namespace Helson
open Filter Topology

theorem capped_inverse {a : ℝ} (ha : 0 < a) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ (∀ x : ℝ, 0 < x → 0 ≤ q x ∧ q x ≤ x⁻¹) ∧
      ∀ x : ℝ, a ≤ x → q x = x⁻¹ := by
  obtain ⟨γ,hc,hg,hd,hl,hu⟩ := exists_ramp (a := a/2) (b := a) (r := a/4)
    (by linarith) (by positivity) (by linarith)
  let q := fun x => γ x / (a/4) * x⁻¹
  refine ⟨q, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds (show 0 < a/2 by positivity)] with y hy
      simp [q, hl y (le_of_lt hy)]
    exact (hc.contDiffAt.div_const _).mul (contDiffAt_id.inv hx)
  · intro x hx
    have h : γ x ≤ a/4 := by
      rcases le_total a x with e|e
      · exact (hu x e).le
      exact ((monotone_of_deriv_nonneg (hc.differentiable le_rfl) (fun y => (hd y).1)) e).trans
        (hu _ le_rfl).le
    exact ⟨mul_nonneg (div_nonneg (hg x).1 (by positivity)) (by positivity),
      mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr h)⟩
  · intro x hx
    simp [q, hu x hx, div_self (show a/4 ≠ 0 by positivity)]

#print axioms capped_inverse
end Helson

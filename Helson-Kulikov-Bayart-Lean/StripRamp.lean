import StripLimit
noncomputable section
namespace Helson
open Real Set Filter

theorem strip_ramp {s t r : ℝ} (hst : s < t) (hr : 0 < r) (hrt : r < t-s) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ x ≤ 1) ∧
      (∀ x, x ≤ s → φ x = 0) ∧ (∀ x, t ≤ x → φ x = 1) ∧
      (∀ x, 0 ≤ deriv φ x) ∧ (∀ x, deriv φ x ≤ 1/r) ∧
      (∀ x, x ∉ Ioo s t → deriv φ x = 0) := by
  obtain ⟨γ,cγ,hγ,hd,hl,hh⟩ := exists_ramp hst hr hrt
  let φ := fun x => γ x / r
  have h₀ (x) : 0 ≤ φ x := div_nonneg (hγ x).1 hr.le
  have h₁ (x) : φ x ≤ 1 := by
    apply (div_le_one hr).mpr
    rcases le_total t x with h|h
    · exact (hh x h).le
    exact ((monotone_of_deriv_nonneg (cγ.differentiable le_rfl) (fun y => (hd y).1)) h).trans
      (hh t le_rfl).le
  have low (x) (hx : x ≤ s) : φ x = 0 := by simp [φ,hl x hx]
  have high (x) (hx : t ≤ x) : φ x = 1 := by simp [φ,hh x hx,hr.ne']
  have de (x) : deriv φ x = deriv γ x/r :=
    ((cγ.differentiable le_rfl x).hasDerivAt.div_const r).deriv
  refine ⟨φ,cγ.div_const r,h₀,h₁,low,high,?_,?_,?_⟩
  · intro x
    rw [de]
    exact div_nonneg (hd x).1 hr.le
  · intro x
    rw [de]
    exact div_le_div_of_nonneg_right (hd x).2 hr.le
  intro x hx
  rcases le_or_gt x s with he|he
  · have hm : IsLocalMin φ x := Eventually.of_forall fun y => (low x he).le.trans (h₀ y)
    exact hm.deriv_eq_zero
  have ht : t ≤ x := le_of_not_gt fun h => hx ⟨he,h⟩
  have hm : IsLocalMax φ x := Eventually.of_forall fun y => (h₁ y).trans (high x ht).ge
  exact hm.deriv_eq_zero

#print axioms strip_ramp
end Helson

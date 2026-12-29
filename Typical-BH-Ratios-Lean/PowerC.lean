import TiltC
namespace TypicalBH
open MeasureTheory Real Filter Topology Radial
theorem powerBoundC {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ᶠ m in atTop, ∀ {n : ℕ} (Λ : Finset (Fin n → ℕ)),
      (gaussian (Coeff Λ)).real {a | (1-1/c)*(c*Λ.card) ≤ (1-1/c)*sumC Λ m a} ≤ r^Λ.card := by
  let t := 1-1/c
  have ht : t < 1 := sub_lt_self _ (by positivity)
  have h := limitmgC ht
  rw [show 1/(1-t) = c by unfold t; rw [sub_sub_cancel,one_div_one_div]] at h
  have hl : c / exp (t*c) < 1 := by
    rw [div_lt_one (exp_pos _), ← log_lt_log_iff hc (exp_pos _), log_exp]
    rw [show t*c = c-1 by unfold t; field_simp]
    exact log_lt_sub_one_of_pos hc hne
  obtain ⟨r,hr,hr1⟩ := exists_between hl
  refine ⟨r,lt_trans (by positivity) hr,hr1,?_⟩
  filter_upwards [h.eventually (lt_mem_nhds hc),
    (h.div_const (exp (t*c))).eventually (gt_mem_nhds hr)] with m hp hb
  intro n Λ
  exact (tiltC Λ m t c hp).trans (pow_le_pow_left₀ (div_nonneg (le_of_lt hp)
    (exp_pos _).le) (le_of_lt hb) _)
#print axioms powerBoundC
end TypicalBH


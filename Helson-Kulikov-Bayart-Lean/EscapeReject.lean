import EscapeMax
import EscapeLayer
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p R H ε : ℝ} {w : Fin n → ℂ} {g : Fin n → ℂ → ℝ}

/-- At least one coordinate fails both acceptance tests. -/
def rejected (p R H ε : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) (t : ℝ) :=
  {y : Fin n → ℂ | ∃ j, t < clock H (radialDepth (y j)) ∧
    (y j ∈ escapeSet p (g j) (w j) (4/ε) ∨
      t < max (H+log (cutoff R)) (clock H (log (diskK w j))))}

theorem rejected_anti : Antitone (rejected p R H ε g w) := by
  intro t s h y hy
  obtain ⟨j,hj,hk⟩ := hy
  exact ⟨j,h.trans_lt hj,hk.imp_right (fun e => h.trans_lt e)⟩

theorem rejected_cover (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R) (he : 0 < ε) (hu : ε ≤ 1)
    {t : ℝ} (ht : H+log (cutoff R) ≤ t) :
    rejected p R H ε g w t ⊆
      {y | t < H+clockCost (ε/10)+(1+2*(ε/10))*escapeW p R g w y} := by
  intro y hy
  obtain ⟨j,hx,hy⟩ := hy
  have hd : 0 < ε/10 := by positivity
  have hd' : ε/10 ≤ 1/10 := by linarith
  have hj : escapeValue p R g w j y ≤ escapeW p R g w y :=
    (floorMax_ge _ _ y).2 j
  change t < _
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 1+2*(ε/10))))
  unfold escapeValue
  split
  · exact hx.trans_le (clock_bound hd hd' (le_max_left _ _) H).1
  rename_i h
  have hK : t < clock H (log (diskK w j)) := by
    rcases hy with h'|h'
    · exact (h (lt_of_le_of_lt (show 4 ≤ 4/ε from (le_div_iff₀ he).mpr (by linarith)) h')).elim
    exact (lt_max_iff.mp h').resolve_left (not_lt.mpr ht)
  have hn := log_nonneg (diskK_ge hw j)
  have hR : R < diskK w j := by
    by_contra! e
    have hl := log_le_log (zero_lt_one.trans_le (diskK_ge hw j)) e
    exact (not_lt.mpr ((clock_mono H hn hl).trans ((clock_eq hr H).le.trans ht))) hK
  rw [if_pos hR]
  exact hK.trans_le (clock_bound hd hd' hn H).2

#print axioms rejected_cover
end Helson

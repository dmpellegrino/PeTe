import Change
import Center

noncomputable section
namespace Helson
open MeasureTheory

def escapeSet (p : ℝ) (g : ℂ → ℝ) (w : ℂ) (S : ℝ) : Set ℂ :=
  {z | S < recentered p g w (shift w z)}

theorem escape_meas (p : ℝ) {g : ℂ → ℝ} (mg : Measurable g) (w : ℂ) (S : ℝ) :
    MeasurableSet (escapeSet p g w S) :=
  measurableSet_lt measurable_const ((recentered_meas p mg w).comp
    (show Measurable (shift w) by unfold shift; fun_prop))

theorem escape_mass {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    {w : ℂ} (hw : ‖w‖ < 1) (S : ℝ) :
    (∫ z in escapeSet p g w S, g z ∂bergman p) =
      ∫ z in {z | S < recentered p g w z}, recentered p g w z ∂bergman p := by
  have he : MeasurableSet {z | S < recentered p g w z} :=
    measurableSet_lt measurable_const (recentered_meas p mg w)
  rw [← integral_indicator (escape_meas p mg w S), ← integral_indicator he,
    phi_bergman hp hw]
  apply integral_congr_ae
  filter_upwards [disk_ae p] with z hz
  have hs : shift w = phi (-w) := by
    funext x
    simp only [shift, phi, map_neg, neg_mul, sub_eq_add_neg, add_comm x]
  simp only [escapeSet, Set.indicator, Set.mem_setOf_eq, hs, phi_left hw hz, smul_eq_mul]
  split
  · rfl
  · exact mul_zero _

theorem escape_bound {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ) (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (ng : ∫ z, g z ∂bergman p = 1)
    {w : ℂ} (hw : ‖w‖ < 1)
    (h : Real.sqrt (recentered p g w 0) ≤ ∫ z, Real.sqrt (recentered p g w z) ∂bergman p)
    {S : ℝ} (hs : 4 ≤ S) :
    (∫ z in escapeSet p g w S, g z ∂bergman p) ≤ 4*(1-recentered p g w 0) := by
  rw [escape_mass hp g mg hw]
  exact centered_tail hp _ (recentered_meas p mg w) (recentered_nonneg p hg hw)
    (recentered_mass hp g hw ng) h hs

#print axioms escape_meas
#print axioms escape_mass
#print axioms escape_bound
end Helson

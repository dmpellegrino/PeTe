import EscapeReject
noncomputable section
namespace Helson
open Real Set MeasureTheory
open scoped Classical
variable {n : ℕ} {p R H ε t : ℝ} {w : Fin n → ℂ} {g : Fin n → ℂ → ℝ}

def acceptCoord (p R H ε : ℝ) (g : ℂ → ℝ) (z : ℂ) (K t : ℝ) (y : ℂ) : ℝ :=
  let a : ℝ := if clock H (radialDepth y) ≤ t then 1 else 0
  let d : ℝ := if max (H+log (cutoff R)) (clock H (log K)) ≤ t then 1 else 0
  a+d*(1-a)*(if y ∈ escapeSet p g z (4/ε) then 0 else 1)

theorem rejection_product (y : Fin n → ℂ) :
    (∏ j, acceptCoord p R H ε (g j) (w j) (diskK w j) t (y j)) = 0 ↔
      y ∈ rejected p R H ε g w t := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ,true_and,rejected,mem_setOf_eq]
  apply exists_congr
  intro j
  unfold acceptCoord
  by_cases ha : clock H (radialDepth (y j)) ≤ t
  · simp [ha,not_lt.mpr ha]
  by_cases hd : max (H+log (cutoff R)) (clock H (log (diskK w j))) ≤ t
  · by_cases h : y j ∈ escapeSet p (g j) (w j) (4/ε) <;>
      simp [ha,hd,h,not_lt.mpr hd,lt_of_not_ge ha]
  simp [ha,hd,lt_of_not_ge ha,lt_of_not_ge hd]

theorem rejected_meas (mg : ∀ j, Measurable (g j)) :
    MeasurableSet (rejected p R H ε g w t) := by
  unfold rejected
  rw [setOf_exists]
  apply MeasurableSet.iUnion
  intro j
  apply MeasurableSet.inter (measurableSet_lt measurable_const
    (show Measurable (fun y : Fin n → ℂ => clock H (radialDepth (y j))) by
      unfold clock radialDepth; fun_prop))
  apply MeasurableSet.union
  · exact (escape_meas p (mg j) (w j) _).preimage (measurable_pi_apply j)
  exact measurableSet_lt (measurable_const (a := t)) (measurable_const (a := max (H+log (cutoff R)) (clock H (log (diskK w j)))))

#print axioms rejection_product
#print axioms rejected_meas
end Helson

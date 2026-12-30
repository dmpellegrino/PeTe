import LevelSlope

noncomputable section
namespace Helson
open MeasureTheory Set

/-- A distributional inequality on positive levels, before cancelling the
hyperbolic area. The factor m(1+m) comes from the isoperimetric profile. -/
def LevelProfile (p : ℝ) (u : ℂ → ℝ) : Prop :=
  let m := closedTail u
  ∀ᵐ t : ℝ, 0 < t → m t * (1 + m t) ≤ m t * (-deriv m t * (p*t))

theorem tail_deriv_ae {m : ℝ → ℝ} (hm : AntitoneOn m (Ioi 0)) :
    ∀ᵐ t : ℝ, 0 < t → HasDerivAt m (deriv m t) t := by
  have h : MonotoneOn (fun t => -m t) (Ioi (0:ℝ)) :=
    fun _ hx _ hy hxy => neg_le_neg (hm hx hy hxy)
  filter_upwards [h.ae_differentiableWithinAt_of_mem] with t ht
  intro h0
  have hd := (ht h0).differentiableAt (Ioi_mem_nhds h0)
  have hd' : DifferentiableAt ℝ m t := by simpa using hd.neg
  exact hd'.hasDerivAt

theorem levels_of_profile {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g)
    (ha : LevelProfile p (fun z => diskV p z * g z)) :
    ClosedLevelMonotone p (fun z => diskV p z * g z) := by
  intro x y hx hxy hy
  rcases hxy.eq_or_lt with he|he
  · rw [he]
  let u := fun z => diskV p z * g z
  let m := closedTail u
  have hm := closedTail_anti hp cg
  apply log_integral_lower hp hx he m hm (closedTail_nonneg u)
  obtain ⟨z,hz,hw⟩ := hy
  unfold LevelProfile at ha
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ha,
    ae_restrict_of_ae (tail_deriv_ae hm)] with t ht ht' hder
  have ht0 := hx.trans ht.1
  have hpos : 0 < m t := closedTail_pos hp cg ht0 hz (ht.2.trans hw)
  exact ⟨deriv m t,hder ht0,le_of_mul_le_mul_left (ht' ht0) hpos⟩

theorem divide_levels {p a : ℝ} (ha : 0 < a) {u : ℂ → ℝ}
    (ho : ClosedLevelMonotone p u) :
    ClosedLevelMonotone p (fun z => u z / a) := by
  have he (t : ℝ) : closedTail (fun z => u z/a) t = closedTail u (t*a) := by
    simp only [closedTail, le_div_iff₀ ha]
  intro x y hx hxy hy
  obtain ⟨z,hz,hyz⟩ := hy
  have h := ho (x*a) (y*a) (mul_pos hx ha) (mul_le_mul_of_nonneg_right hxy ha.le)
    ⟨z,hz,(lt_div_iff₀ ha).mp hyz⟩
  rw [Real.mul_rpow (hx.le.trans hxy) ha.le, Real.mul_rpow hx.le ha.le,
    mul_right_comm _ (a^(1/p)), mul_right_comm (x^(1/p)) (a^(1/p))] at h
  rw [he, he]
  exact le_of_mul_le_mul_right h (Real.rpow_pos_of_pos ha _)

#print axioms tail_deriv_ae
#print axioms levels_of_profile
#print axioms divide_levels
end Helson

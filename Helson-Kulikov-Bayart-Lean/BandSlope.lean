import DifferentialProfile

noncomputable section
namespace Helson
open MeasureTheory Set Filter
open scoped Topology

/-- Pass to the right limit in the annular inequality, without dividing by the
measure of the superlevel set. -/
theorem profile_of_bands {p : ℝ} (hp : 1 < p) {f : ℂ → ℝ} (cf : Continuous f)
    (h : let m := closedTail (fun z => diskV p z * f z)
         ∀ a b : ℝ, 0 < a → a < b →
           (b-a) * (m b * (1+m b)) ≤ (m a - m b) * (b * p * m a)) :
    LevelProfile p (fun z => diskV p z * f z) := by
  let m := closedTail (fun z => diskV p z * f z)
  have hm : AntitoneOn m (Ioi 0) := closedTail_anti hp cf
  unfold LevelProfile
  filter_upwards [tail_deriv_ae hm] with a ha
  intro ha0
  have hd : HasDerivAt m (deriv m a) a := ha ha0
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE a)
  have hv : Tendsto m (𝓝[>] a) (𝓝 (m a)) := hd.continuousAt.continuousWithinAt
  have ht : Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) := nhdsWithin_le_nhds
  have lhs : Tendsto (fun b => m b * (1+m b)) (𝓝[>] a) (𝓝 (m a * (1+m a))) :=
    hv.mul (tendsto_const_nhds.add hv)
  have rhs : Tendsto (fun b => -slope m a b * (b * p * m a)) (𝓝[>] a)
      (𝓝 (-deriv m a * (a * p * m a))) :=
    hs.neg.mul ((ht.mul_const p).mul_const (m a))
  change m a * (1+m a) ≤ m a * (-deriv m a * (p*a))
  rw [show m a * (-deriv m a * (p*a)) = -deriv m a * (a*p*m a) by ring]
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [self_mem_nhdsWithin] with b hab
  have hh : a < b := hab
  rw [slope_def_field, ← neg_div, neg_sub, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hh),
    mul_comm _ (b-a)]
  exact h a b ha0 hh

#print axioms profile_of_bands
end Helson

import SliceRotation
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {p s : ℝ} {n : ℕ}

theorem norm_pair_sq {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem energy_plus (hp : 1 < p) (hs : 0 < s) (i : Fin n) (x y : DiskHilbert n p) :
    coordEnergy p s i (x+y : DiskHilbert n p) ≤ 2*(coordEnergy p s i x+coordEnergy p s i y) := by
  let D := fun (u : DiskHilbert n p) (t : ℝ) => ‖u-turnOp hp (axisTurn i t) u‖^2
  have h (t) : D (x+y) t ≤ 2*(D x t+D y t) := by
    unfold D
    rw [map_add,add_sub_add_comm]
    exact norm_pair_sq _ _
  have hi (u) : Integrable (D u) (angleMeasure s) := (axis_integral hp hs u i).1
  have he (u) : (∫ t, D u t ∂angleMeasure s) = 2*coordEnergy p s i u :=
    (axis_integral hp hs u i).2
  have ha : Integrable (fun t => D x t+D y t) (angleMeasure s) := (hi x).add (hi y)
  have k := integral_mono (hi (x+y)) (ha.const_mul 2) h
  rw [integral_const_mul,integral_add (hi x) (hi y),he,he,he] at k
  linarith

theorem one_sub_bound (hp : 1 < p) (hs : 0 < s) (x y : OneDisk p) :
    oneEnergy s (x-y) ≤ 2*oneEnergy s x + 4*‖y‖^2 := by
  letI := angle_probability hs
  have h (t) : oneGap (x-y) t ≤ 2*oneGap x t + 8*‖y‖^2 := by
    unfold oneGap
    rw [map_sub,sub_sub_sub_comm,sub_eq_add_neg (x - _)]
    have k := norm_pair_sq (x-oneTurn p t x) (-(y-oneTurn p t y))
    rw [norm_neg] at k
    have hb := norm_sub_le y (oneTurn p t y)
    rw [LinearIsometry.norm_map] at hb
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have hi := (gap_integrable hp hs x).const_mul (2:ℝ)
  have ha : Integrable (fun t => 2*oneGap x t + 8*‖y‖^2) (angleMeasure s) :=
    hi.add (integrable_const _)
  have k := integral_mono (gap_integrable hp hs (x-y)) ha h
  rw [integral_add hi (integrable_const _),integral_const_mul,integral_const] at k
  simp [Measure.real] at k
  unfold oneEnergy
  linarith

namespace ClockData
open scoped Classical
variable (a : ClockData n p)

def innerSet (t : ℝ) := {z | a.depth z ≤ t}
def outerSet (t : ℝ) := {z | t < a.depth z}
def badSet (i : Fin (n+1)) (t : ℝ) := {z | t < a.depth z ∧ z ∈ a.exc i}
theorem inner_meas (t : ℝ) : MeasurableSet (a.innerSet t) :=
  measurableSet_le a.depth_meas measurable_const
theorem outer_meas (t : ℝ) : MeasurableSet (a.outerSet t) :=
  measurableSet_lt measurable_const a.depth_meas
theorem bad_meas (i : Fin (n+1)) (t : ℝ) : MeasurableSet (a.badSet i t) :=
  (a.outer_meas t).inter (a.exc_meas i)

theorem outside_diff (i : Fin (n+1)) (t : ℝ) :
    cutMap (a.outside_meas i t) (a.B i) = cutMap (a.outer_meas t) (a.B i) -
      cutMap (a.bad_meas i t) (a.B i) := by
  apply Lp.ext
  filter_upwards [mask_ae (a.outside_meas i t) (a.B i),mask_ae (a.outer_meas t) (a.B i),
    mask_ae (a.bad_meas i t) (a.B i),Lp.coeFn_sub (cutMap (a.outer_meas t) (a.B i))
      (cutMap (a.bad_meas i t) (a.B i))] with z h k l r
  rw [h,r,Pi.sub_apply,k,l]
  by_cases ht : t < a.depth z <;> by_cases he : z ∈ a.exc i <;>
    simp [Set.indicator,outside,outerSet,badSet,ht,he]

theorem outer_energy (hp : 1 < p) (hs : 0 < s) (i : Fin (n+1)) (t : ℝ) :
    oneEnergy s (cutMap (a.outside_meas i t) (a.B i)) ≤
      2*oneEnergy s (a.B i) + 4*‖cutMap (a.bad_meas i t) (a.B i)‖^2 := by
  rw [a.outside_diff]
  refine (one_sub_bound hp hs _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (energy_cut hp hs _ ?_ _) (by norm_num)) le_rfl)
  intro θ z
  simp [outerSet,depth,radialDepth,turn_norm]

end ClockData
end Helson

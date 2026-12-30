import Transport
import KernelInverse
import ResidualSplit
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
open scoped Classical
variable {n : ℕ} {p κ : ℝ}
variable (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) (R H : ℝ)

def paperClock :=
  polyClock hp hk P w R H (fun i => concreteKernel hp hk (hw i))
    (fun i => centerVector hp hk P i (w i)) (fun i => centerVector_small hp hk P hn i (hw i))

theorem original_residual (i : Fin (n+1)) :
    ‖(paperClock hp hk P hn hw R H).residual hp (polyVector hp hk P) i‖^2 =
      sliceError p κ P i (w i) := by
  have e := slice_transport hp hk P i (hw i) (fun _ hx => kernel_inverse p κ (hw i) hx)
    (fun _ => 1)
  simp only [one_mul] at e
  exact (residual_split hp hk P i (hw i)).trans e

theorem original_sum (hpk : p ≤ κ) (hu : κ ≤ 2)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    (p-1)*(∑ i, ‖(paperClock hp hk P hn hw R H).residual hp (polyVector hp hk P) i‖^2) ≤
    10*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P) := by
  simp_rw [original_residual hp hk P hn hw R H]
  exact sum_slice_error hp hpk hu P hn hw hc

def permittedDepth (p : ℝ) (g : ℂ → ℝ) (w z : ℂ) :=
  if z ∈ escapeSet p g w (4/(p-1)) then 0 else radialDepth (phi (-w) z)

def admittedError (p κ : ℝ) (P : MvPolynomial (Fin (n+1)) ℂ) (i : Fin (n+1)) (u : ℂ) :=
  ∫ x in {x | recentered p (polynomialMarginal p κ P i) u x ≤ 4/(p-1)},
    radialDepth x * sliceSquare p κ P i u x ∂bergman p

theorem original_weight (i : Fin (n+1)) :
    let a := paperClock hp hk P hn hw R H
    let G := polyVector hp hk P
    (∫ y, a.window hp G i y ∂bergmanLaw (n+1) p) ≤
      5*(admittedError p κ P i (w i) + log 4*‖a.residual hp G i‖^2) := by
  intro a G
  letI := bergman_law_probability (n+1) hp
  let Z := a.residual hp G i
  let g := polynomialMarginal p κ P i
  let W := permittedDepth p g (w i)
  let F := fun y : Fin (n+1) → ℂ => W (y i)*‖Z y‖^2
  have hz := (memLp_two_iff_integrable_sq_norm (Lp.memLp Z).aestronglyMeasurable).mp (Lp.memLp Z)
  obtain ⟨C,hG⟩ := vector_bdd hp hk P
  obtain ⟨M,hm⟩ := kernel_density_bdd hp (hw i) (concrete_kernel_density hp hk (hw i))
  have hi := a.residual_moment hp G i (hw i) hG hm
  have h0 (y) : 0 ≤ F y := by
    unfold F W permittedDepth
    split
    · simp
    · exact mul_nonneg (le_max_left _ _) (sq_nonneg _)
  have he (y) : a.remainderCost hp G i y = F y + log 4*a.weight hp G i y := by
    change (radialDepth (phi (-w i) (y i)) + log 4) *
      (if y i ∈ escapeSet p g (w i) (4/(p-1)) then 0 else ‖Z y‖^2) =
      F y + log 4*(if y i ∈ escapeSet p g (w i) (4/(p-1)) then 0 else ‖Z y‖^2)
    unfold F W permittedDepth
    split <;> ring
  have mf : Measurable F := by
    have mw : Measurable W := Measurable.ite (a.exc_meas i) measurable_const
      (by unfold radialDepth phi; fun_prop)
    exact (mw.comp (measurable_pi_apply i)).mul ((Lp.stronglyMeasurable Z).measurable.norm.pow_const 2)
  have iF : Integrable F (bergmanLaw (n+1) p) := by
    apply hi.mono' mf.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (h0 y),he]
    exact le_add_of_nonneg_right (mul_nonneg (log_nonneg (by norm_num))
      (by unfold ClockData.weight; split <;> positivity))
  have hF : (∫ y, F y ∂bergmanLaw (n+1) p) = admittedError p κ P i (w i) := by
    refine (residual_split_weight hp hk P i (hw i) W iF).trans ?_
    rw [slice_transport hp hk P i (hw i) (fun _ hx => kernel_inverse p κ (hw i) hx)]
    unfold admittedError
    rw [← integral_indicator (measurableSet_le (recentered_meas p
      (poly_marginal_cont hp hk P i).measurable _) measurable_const)]
    apply integral_congr_ae
    filter_upwards [disk_ae p] with x hx
    have es : shift (w i) = phi (-w i) := by
      funext z
      simp only [shift,phi,map_neg,neg_mul,sub_eq_add_neg,add_comm z]
    simp only [W,permittedDepth,escapeSet,mem_setOf_eq,es,phi_left (hw i) hx,Set.indicator,g]
    split
    · rename_i h
      rw [if_neg (not_le.mpr h),zero_mul]
    · rename_i h
      rw [if_pos (le_of_not_gt h)]
  refine (a.window_bound hp hw G i hi).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← hF,lp_sq_integral,← integral_const_mul,← integral_add iF (hz.const_mul _)]
  apply integral_mono hi (iF.add (hz.const_mul _))
  intro y
  rw [he,Pi.add_apply]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (log_nonneg (by norm_num))
  unfold ClockData.weight
  split
  · exact sq_nonneg _
  · exact le_rfl

#print axioms original_sum
#print axioms original_weight
end Helson

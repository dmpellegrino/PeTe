import BoundedKernels
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped Classical
variable {p : ℝ} {n : ℕ}

theorem kernel_density_bdd (hp : 1 < p) {w : ℂ} (hw : ‖w‖ < 1) {B : OneDisk p}
    (hb : ∀ᵐ z ∂bergman p, ‖B z‖^2 = jac (-w) z ^ p) :
    ∃ M : ℝ, ∀ᵐ z ∂bergman p, ‖B z‖ ≤ M := by
  obtain ⟨C,hc⟩ := centered_bdd hp (continuous_const (y := (1:ℝ)))
    (show ‖-w‖ < 1 by rwa [norm_neg])
  refine ⟨C+1,?_⟩
  filter_upwards [hc,hb] with z hz he
  simp only [recentered,mul_one] at hz
  nlinarith [sq_nonneg (‖B z‖ - 1)]

theorem kernel_cancel (p : ℝ) {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    jac w z ^ p * jac (-w) (phi w z) ^ p = 1 := by
  have hn : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have he := phi_balance hw' (phi_disk hw hz.le)
  rw [phi_left hw hz.le,phi_balance hw hz.le,← mul_assoc] at he
  have hi := mul_right_cancel₀ hn.ne' (he.symm.trans (one_mul _).symm)
  rw [mul_comm,← Real.mul_rpow (jac_pos hw' (phi_disk hw hz.le)).le
    (jac_pos hw hz.le).le,hi,Real.one_rpow]

namespace ClockData
variable (a : ClockData n p)

theorem bad_change (hp : 1 < p) (i : Fin (n+1)) (hw : ‖a.w i‖ < 1)
    (hb : ∀ᵐ z ∂bergman p, ‖a.B i z‖^2 = jac (-a.w i) z ^ p) :
    (∫ z, a.badCost i z ∂bergman p) =
      ∫ z in {z | 4/a.ε < recentered p (a.g i) (a.w i) z}, radialDepth z + log 4 ∂bergman p := by
  let F := fun z => shiftedDepth (a.w i) z * (if z ∈ a.exc i then jac (-a.w i) z ^ p else 0)
  have he : a.badCost i =ᵐ[bergman p] F := by
    filter_upwards [hb] with z hz
    unfold badCost badWeight F shiftedDepth
    rw [hz]
  have hm := measurableSet_lt (measurable_const (a := 4/a.ε))
    (recentered_meas p (a.mg i) (a.w i))
  rw [integral_congr_ae he,← integral_indicator hm,phi_bergman hp hw]
  apply integral_congr_ae
  filter_upwards [disk_interior hp] with z hz
  have hs : shift (a.w i) = phi (-a.w i) := by
    funext x
    simp only [shift,phi,map_neg,neg_mul,sub_eq_add_neg,add_comm x]
  simp only [F,shiftedDepth,exc,escapeSet,Set.indicator,Set.mem_setOf_eq,hs,
    phi_left hw hz.le,smul_eq_mul]
  split
  · rw [mul_left_comm,kernel_cancel p hw hz,mul_one]
  · simp

theorem exceptional_recentered (hp : 1 < p) (hw : ∀ i, ‖a.w i‖ < 1) (i : Fin (n+1))
    (hb : ∀ᵐ z ∂bergman p, ‖a.B i z‖^2 = jac (-a.w i) z ^ p) :
    IntegrableOn (a.exceptionalMass i) (Ici a.start) ∧
    (∫ t in Ici a.start, a.exceptionalMass i t) ≤
      5 * ∫ z in {z | 4/a.ε < recentered p (a.g i) (a.w i) z},
        radialDepth z + log 4 ∂bergman p := by
  obtain ⟨M,hm⟩ := kernel_density_bdd hp (hw i) hb
  rw [← a.bad_change hp i (hw i) hb]
  exact a.exceptional_bound hp hw i (a.bad_integrable hp i (hw i) hm)

#print axioms exceptional_recentered
end ClockData

theorem escape_depth_point (hp : 1 < p) (hu : p ≤ 2) {z : ℂ} (hz : ‖z‖ < 1)
    {x : ℝ} (hx : 4/(p-1) < x) :
    radialDepth z + log 4 ≤ (p-1)/4 * (x * max 0 (-log (x * diskV p z))) + 2*x := by
  have he := sub_pos.mpr hp
  have ht : 4 ≤ 4/(p-1) := (le_div_iff₀ he).mpr (by linarith)
  have hx0 : 0 < x := by linarith
  have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ (p-1)/4*x by
    linarith [(div_lt_iff₀ he).mp hx]) (le_max_left (0:ℝ) (-log (x * diskV p z)))
  have h2 := le_max_right (0:ℝ) (-log (x * diskV p z))
  have h3 : log (x * diskV p z) = log x - p * radialDepth z := by
    rw [log_mul hx0.ne' (diskV_pos p hz).ne',diskV,Real.log_rpow
      (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z]),depth_formula hz]
    ring
  have h4 := mul_nonneg he.le (show 0 ≤ radialDepth z from le_max_left _ _)
  linarith [log_le_sub_one_of_pos hx0,log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]

open MvPolynomial

theorem marginal_escape_depth {κ : ℝ} (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (j : Fin n) {w : ℂ} (hw : ‖w‖ < 1) :
    let g := polynomialMarginal p κ P j
    let f := recentered p g w
    (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
    (∫ z in {z | 4/(p-1) < f z}, radialDepth z + log 4 ∂bergman p) ≤
      ((1+310*stabilityConstant 1632)/(p-1)) * diskDeficit p g := by
  intro g f hl
  letI := bergman_probability hp
  have hk := hp.trans_le hpk
  have cg := poly_marginal_cont hp hk P j
  have mg := recentered_meas p cg.measurable w
  have hg := recentered_nonneg p (poly_marginal_nonneg p κ P j) hw
  have ng := recentered_mass hp g hw (poly_marginal_mass hp hk P hn j)
  have hs := recentered_sqrt_mean hp hk P j hw
  have ht := marginal_tail hp hpk hu P hn j hw hl
  have hb := marginal_stability_by_levels hp hpk hu P hn j hw
    (order_of_capacity disk_capacity hp hk hu P hn j) hl
  have hd0 : 0 ≤ 1-f 0 := (integral_nonneg (fun z => sq_nonneg (√(f z)-√(f 0)))).trans
    (centered_hellinger hp f mg hg ng hs).2
  have hd : 1-f 0 ≤ 5 * stabilityConstant 1632 * diskDeficit p g :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hb
  have he := sub_pos.mpr hp
  have h4 : 4 ≤ 4/(p-1) := (le_div_iff₀ he).mpr (by linarith)
  have hm := centered_tail hp f mg hg ng hs (le_refl 4)
  have ig := (sqrt_density hp f mg hg ng).1
  have ie := ent_integrable mg hg (centered_bdd hp cg hw) (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ hz => diskV_pos p hz)
  let T := fun z => f z * max 0 (-log (f z * diskV p z))
  have it : Integrable T (bergman p) := by
    apply ((integrable_const (0:ℝ)).sup ie.neg).congr
    filter_upwards with z
    have hn : 0 ≤ f z := hg z
    simp only [Pi.sup_apply,Pi.neg_apply,T,ent,mul_max_of_nonneg _ _ hn,
      mul_zero,mul_neg] <;> rfl
  let E := {z | 4 < f z}
  have me : MeasurableSet E := measurableSet_lt measurable_const mg
  have mS : MeasurableSet {z | 4/(p-1) < f z} := measurableSet_lt measurable_const mg
  have i1 := (it.indicator me).const_mul ((p-1)/4)
  have i2 := (ig.indicator me).const_mul 2
  rw [← integral_indicator mS]
  refine (integral_mono_ae (((depth_integrable hp).add (integrable_const (log 4))).indicator mS)
    (i1.add i2) ?_).trans ?_
  · filter_upwards [disk_interior hp] with z hz
    simp only [Pi.add_apply,Set.indicator,E,mem_setOf_eq]
    by_cases hx : 4/(p-1) < f z
    · rw [if_pos hx,if_pos (h4.trans_lt hx),if_pos (h4.trans_lt hx)]
      exact escape_depth_point hp (hpk.trans hu) hz hx
    · rw [if_neg hx]
      have hn : 0 ≤ f z := hg z
      have : 0 ≤ T z := mul_nonneg (hg z) (le_max_left _ _)
      split <;> positivity
  · simp only [Pi.add_apply]
    rw [integral_add i1 i2,integral_const_mul,integral_const_mul,integral_indicator me,
      integral_indicator me]
    change (p-1)/4 * tailCost p f + 2*(∫ z in {z | 4 < f z}, f z ∂bergman p) ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (p-1)/4))
      (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))).trans ?_
    have hd' := mul_le_of_le_one_left hd0 (show p-1 ≤ 1 by linarith)
    change (p-1)/4 * (4*(1+270*stabilityConstant 1632)/(p-1)^2 * diskDeficit p g) + 2*(4*(1-f 0)) ≤ _
    have h8 : 2*(4*(1-f 0)) ≤ 40*stabilityConstant 1632*diskDeficit p g/(p-1) := by
      apply (le_div_iff₀ he).mpr
      linarith only [hd,hd']
    refine (add_le_add le_rfl h8).trans_eq ?_
    field_simp
    <;> ring

#print axioms marginal_escape_depth
end Helson

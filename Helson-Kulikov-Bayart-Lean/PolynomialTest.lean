import IntegratedTest
noncomputable section
namespace Helson
open Real MeasureTheory
open scoped Classical
variable {p R K : ℝ} {g a : ℂ → ℝ} {w : ℂ}

theorem test_jac_cont (hw : ‖w‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ContinuousAt (jac (-w)) x := by
  have hd := phi_denom (show ‖-w‖ < 1 by rwa [norm_neg]) hx
  unfold jac
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr hd)

theorem part_int (hp : 1 < p) (hw : ‖w‖ < 1) (ca : Continuous a) (cg : Continuous g)
    (R K : ℝ) : Integrable (fun z => a z * testPart p R g w K z) (bergman p) := by
  have hi : Integrable (fun z => a z * (if R < K then max 0 (rankCoeff K * jac (-w) z) else 0))
      (bergman p) := by
    apply disk_cont_integrable hp
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    apply ContinuousAt.continuousWithinAt
    have hj := test_jac_cont hw hz
    by_cases h : R < K
    · simp only [if_pos h]
      exact ca.continuousAt.mul (continuousAt_const.max (continuousAt_const.mul hj))
    · simp only [if_neg h,mul_zero]
      exact continuousAt_const
  have hc : Continuous (fun z => radialTest p (g z) z) := by
    unfold radialTest
    exact (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (sub_nonneg.mpr hp.le))).mul cg
  have hj : Integrable (fun z => a z * max 0 (radialTest p (g z) z)) (bergman p) := disk_cont_integrable hp (ca.mul (continuous_const.max hc)).continuousOn
  apply (hi.add (hj.indicator (escape_meas p cg.measurable w 4))).congr
  filter_upwards with z
  by_cases h : z ∈ escapeSet p g w 4 <;> simp [testPart,Set.indicator,h,mul_add]

theorem cost_int (hp : 1 < p) (hw : ‖w‖ < 1) (cg : Continuous g) (hg : ∀ z, 0 ≤ g z)
    (R K : ℝ) : Integrable (fun z => g z * testCost p R g w K z) (bergman p) := by
  letI := bergman_probability hp
  have ie := ent_integrable cg.measurable hg (disk_bdd hp cg) (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ hz => diskV_pos p hz)
  have hi := (integrable_const (0:ℝ)).sup ie.neg
  have hj : Integrable (fun z => g z * (if R < K then
      4*(rankCoeff K*(K/jac (-w) z)^((1:ℝ)/4)) else 0)) (bergman p) := by
    apply disk_cont_integrable hp
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    apply ContinuousAt.continuousWithinAt
    have hv := jac_pos (show ‖-w‖ < 1 by rwa [norm_neg]) hz
    by_cases h : R < K
    · simp only [if_pos h]
      exact cg.continuousAt.mul (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_const.div (test_jac_cont hw hz) hv.ne').rpow_const (Or.inr (by norm_num)))))
    · simp only [if_neg h,mul_zero]
      exact continuousAt_const
  have hm := escape_meas p cg.measurable w 4
  apply ((hi.indicator hm).add (hj.indicator hm.compl)).congr
  filter_upwards with z
  by_cases h : z ∈ escapeSet p g w 4
  · simp only [Pi.add_apply,Set.indicator,h,Set.mem_compl_iff,not_true_eq_false,if_false,add_zero,testCost,if_pos h,Pi.sup_apply,Pi.neg_apply,if_true,ent]
    rcases le_total 0 (-log (g z * diskV p z)) with hl|hl
    · rw [max_eq_right hl,max_eq_right (by nlinarith [hg z])]
      ring
    · rw [max_eq_left hl,max_eq_left (by nlinarith [hg z]),mul_zero]
  · simp [Set.indicator,h,testCost]

#print axioms part_int
#print axioms cost_int
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real Set
variable {n : ℕ} {p κ R : ℝ}

def scaleLoss (L : ℝ) := L + log (1+80*exp (2*stabilityConstant 1632*L))

theorem polynomial_test (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R)
    (ho : √(cutoff R)*commonOverlap p (tensorDensity (polynomialMarginal p κ P)) ≤
      80 * exp (2*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P))) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    (∫ y, escapeW p R g w y ∂polyLaw p κ P) ≤ orbitGain p q +
      log (2 + partMass p R q g w) + scaleLoss (marginalLoss p g) + errorMass p R g w := by
  let q := polynomialDensity κ P
  let g := polynomialMarginal p κ P
  have hk := hp.trans_le hpk
  have cq := polynomial_cont hk P
  have hq := polynomial_nonneg κ P
  have cg := poly_marginal_cont hp hk P
  have hg := poly_marginal_nonneg p κ P
  have iw := (rejected_product_bound hp hpk hu P hn hw hr 0).1
  have ht : ∀ᵐ y ∂bergmanLaw n p, ENNReal.ofReal (q y) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [polyLaw,integrable_withDensity_iff_integrable_smul' cq.measurable.ennreal_ofReal ht] at iw
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hq _)] at iw
  have hm : HasMarginals p q g := coord_marginal hp _ cq hq hn
  have h := integrated_test hp hr hw cq hq hn hm cg hg iw
    (fun j => part_int hp (hw j) (slice_continuous hp _ (orbit_cont_mean cq) j) (cg j) R _)
    (fun j => cost_int hp (hw j) (cg j) (hg j) R _)
  dsimp only
  rw [polyLaw,integral_withDensity_eq_integral_toReal_smul cq.measurable.ennreal_ofReal ht]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hq _)]
  exact h.trans (add_le_add (add_le_add le_rfl (polynomial_scale_gap hp hk hu P hn hr ho)) le_rfl)

#print axioms polynomial_test

theorem integrated_rejection (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let μ := polyLaw p κ P
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*stabilityConstant 1632)*L ∧
      (∫ y, escapeW p R g w y ∂μ) ≤ orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w ∧
      ∀ H : ℝ, 0 ≤ H →
        let mass := fun t => μ.real {y : Fin n → ℂ |
          (∏ j, acceptCoord p R H (p-1) (g j) (w j) (diskK w j) t (y j)) = 0}
        let T := H+log (cutoff R)
        IntegrableOn mass (Ici T) ∧
        logPair p κ P ≤ (2/κ)*(∫ t in Ici T, energyTime p (mazurPoly κ P) t) +
          log (cutoff R) + 2*H + rotationError L + 2*exp (-1) ∧
        (2/κ)*((1+(p-1)/10)*(∫ t in Ici T, mass t))+log (cutoff R) ≤
          2*(orbitGain p q + log (2 + partMass p R q g w) + scaleLoss L + errorMass p R g w)
            +64*log (320/(p-1)) := by
  obtain ⟨w,R,hw,hc,hr,he,hf,ho,ht⟩ := angular_multiplier hp hpk hu P hn
  have hb := polynomial_test hp hpk hu P hn hw hr ho
  refine ⟨w,R,hw,hc,hr,he,hf,hb,?_⟩
  intro H hH
  obtain ⟨_,hi,hl⟩ := rejected_product_bound hp hpk hu P hn hw hr H
  exact ⟨hi,ht H hH,hl.trans (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num)) le_rfl)⟩

#print axioms integrated_rejection
end Helson

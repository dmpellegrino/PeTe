import BoundedKernels
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p s : ℝ}

theorem coord_le_spin (hp : 1 < p) (hs : 0 < s) (i : Fin n) (G : DiskHilbert n p) :
    coordEnergy p s i G ≤ spinEnergy p s G := by
  have mg := (Lp.stronglyMeasurable G).measurable
  have ig := (memLp_two_iff_integrable_sq_norm mg.aestronglyMeasurable).mp (Lp.memLp G)
  have hd (k : Mode n) : 0 ≤ damping s (k i) ∧ damping s (k i) ≤ 1 :=
    ⟨(damping_bounds hs.le _).1,(damping_bounds hs.le _).2.1⟩
  have hj (k : Mode n) : 0 ≤ jointDamping s k ∧ jointDamping s k ≤ 1 :=
    ⟨(damping_sum hs.le _).1,(damping_sum hs.le _).2.1⟩
  rw [(raw_spectrum hp hs mg ig).2]
  apply integral_mono_ae (sliceForm_int hp mg ig (d := fun k => damping s (k i)) hd)
    (raw_spectrum hp hs mg ig).1
  filter_upwards [(raw_norm hp mg ig).1] with y hy
  have a := (spectral_sum (d := fun k => damping s (k i)) hd (hy.toLp _)).1
  have b := (spectral_sum hj (hy.toLp _)).1
  simp_rw [phase_coeff hy] at a b
  apply a.tsum_le_tsum _ b
  intro k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (Finset.single_le_sum (f := fun j => |(k j : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) (neg_nonpos.mpr hs.le)

namespace ClockData
variable (a : ClockData n p)

theorem inner_rotate (hp : 1 < p) (i : Fin (n+1)) (t : ℝ)
    (u : Fin (n+1) → ℝ) (G : DiskHilbert (n+1) p) :
    turnOp hp u (coordCut i (a.inner_meas t) G) =
      coordCut i (a.inner_meas t) (turnOp hp u G) := by
  apply Lp.ext
  let V := (fun y : Fin (n+1) → ℂ => y i) ⁻¹' a.innerSet t
  have h : MeasurableSet V := (a.inner_meas t).preimage (measurable_pi_apply i)
  filter_upwards [turn_ae hp u (coordCut i (a.inner_meas t) G),
    (spin_bergman hp u).quasiMeasurePreserving.ae (mask_ae h G),
    mask_ae h (turnOp hp u G),turn_ae hp u G] with y ha b c d
  refine ha.trans (b.trans (Eq.trans ?_ c.symm))
  change V.indicator (⇑G) (spin u y) = V.indicator (⇑(turnOp hp u G)) y
  have hv : spin u y ∈ V ↔ y ∈ V := by
    change turn (u i) (y i) ∈ a.innerSet t ↔ y i ∈ a.innerSet t
    simp [innerSet,depth,radialDepth,turn_norm]
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem (hv.mpr hy),Set.indicator_of_mem hy]
    exact d.symm
  · rw [Set.indicator_of_not_mem (mt hv.mp hy),Set.indicator_of_not_mem hy]

theorem inner_contract (hp : 1 < p) (hs : 0 < s) (i : Fin (n+1)) (t : ℝ)
    (G : DiskHilbert (n+1) p) :
    coordEnergy p s i (coordCut i (a.inner_meas t) G) ≤ coordEnergy p s i G := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← (axis_integral hp hs _ i).2,← (axis_integral hp hs G i).2]
  apply integral_mono (axis_integral hp hs _ i).1 (axis_integral hp hs G i).1
  intro v
  dsimp only
  rw [a.inner_rotate,← map_sub]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [mask_ae ((a.inner_meas t).preimage (measurable_pi_apply i))
    (G-turnOp hp (axisTurn i v) G)] with y h
  unfold coordCut
  rw [h]
  simp only [indicator]
  split <;> simp

theorem remainder_meas (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) :
    Measurable (a.remainderEnergy hp G i) := by
  letI := bergman_law_probability (n+1) hp
  let R := a.residual hp G i
  let D := fun (z : ℝ × ℝ) => ‖a.innerPart hp G i z.1 -
    turnOp hp (axisTurn i z.2) (a.innerPart hp G i z.1)‖^2
  let F := fun (z : ℝ × ℝ) (y : Fin (n+1) → ℂ) =>
    if a.depth (y i) ≤ z.1 then ‖R y - R (spin (axisTurn i z.2) y)‖^2 else 0
  have mf : Measurable F.uncurry := by
    have mc : Continuous (fun x : (ℝ × ℝ) × (Fin (n+1) → ℂ) =>
        spin (axisTurn i x.1.2) x.2) := by
      have c := axis_cont i
      unfold spin
      fun_prop
    have mr := (Lp.stronglyMeasurable R).measurable
    exact Measurable.ite (measurableSet_le (a.depth_meas.comp
      ((measurable_pi_apply i).comp measurable_snd)) (measurable_fst.comp measurable_fst))
      (((mr.comp measurable_snd).sub (mr.comp mc.measurable)).norm.pow_const 2) measurable_const
  have md : Measurable D := by
    suffices e : D = fun z => ∫ y, F z y ∂bergmanLaw (n+1) p by
      rw [e]
      exact mf.stronglyMeasurable.integral_prod_right.measurable
    funext z
    unfold D innerPart
    rw [a.inner_rotate,← map_sub,lp_sq_integral]
    apply integral_congr_ae
    let u := axisTurn i z.2
    filter_upwards [mask_ae ((a.inner_meas z.1).preimage (measurable_pi_apply i))
      (R-turnOp hp u R),Lp.coeFn_sub R (turnOp hp u R),turn_ae hp u R] with y h k l
    change ‖cutMap _ (R-turnOp hp u R) y‖^2 = _
    rw [h]
    unfold F
    by_cases hy : a.depth (y i) ≤ z.1
    · rw [Set.indicator_of_mem (show y ∈ (fun f : Fin (n+1) → ℂ => f i) ⁻¹' a.innerSet z.1 from hy),
        if_pos hy,k,Pi.sub_apply,l]
      rfl
    · rw [Set.indicator_of_not_mem (show y ∉ (fun f : Fin (n+1) → ℂ => f i) ⁻¹' a.innerSet z.1 from hy),
        if_neg hy,norm_zero]
      norm_num
  let K := fun t v => (ENNReal.ofReal (poissonDensity (exp (-t)) v)).toReal * D (t,v)
  have mk : Measurable K.uncurry := by
    apply Measurable.mul _ md
    unfold poissonDensity
    fun_prop
  let ν := volume.restrict (Icc (-π) π)
  suffices e : a.remainderEnergy hp G i = fun t => (∫ v, K t v ∂ν)/2 by
    rw [e]
    exact mk.stronglyMeasurable.integral_prod_right.measurable.div_const _
  funext t
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm,remainderEnergy,← (axis_integral hp (exp_pos _) _ i).2,angleMeasure,
    integral_withDensity_eq_integral_toReal_smul (poisson_cont (exp_pos _)).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

theorem remainder_pointwise (hp : 1 < p) (G : DiskHilbert (n+1) p)
    (i : Fin (n+1)) (t : ℝ) :
    a.remainderEnergy hp G i t ≤ 2 * (energyTime p G t + a.kernelEnergy i t) := by
  have e : a.innerPart hp G i t = coordCut i (a.inner_meas t) G +
      coordSlice hp i (cutMap (a.inner_meas t) (a.B i)) (-a.u i) := by
    unfold innerPart residual
    rw [map_sub,coord_restrict,map_neg,sub_eq_add_neg]
  unfold remainderEnergy
  rw [e]
  refine (energy_plus hp (exp_pos _) i _ _).trans ?_
  rw [factor_energy hp (exp_pos _),norm_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add ((a.inner_contract hp (exp_pos _) i t G).trans
    (coord_le_spin hp (exp_pos _) i G)) ?_
  have hu := a.small i
  have hu2 : ‖a.u i‖^2 ≤ 1 := by nlinarith [norm_nonneg (a.u i)]
  refine (mul_le_of_le_one_right (one_nonneg _ _) hu2).trans ?_
  unfold kernelEnergy
  split
  · exact energy_cut hp (exp_pos _) (a.inner_meas t)
      (fun θ z => by simp [innerSet,depth,radialDepth,turn_norm]) (a.B i)
  · exact le_rfl

theorem remainder_integrable (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1))
    (hg : IntegrableOn (energyTime p G) (Ici a.start))
    (hk : IntegrableOn (a.kernelEnergy i) (Ici a.start)) :
    IntegrableOn (a.remainderEnergy hp G i) (Ici a.start) := by
  unfold IntegrableOn at hg hk ⊢
  apply ((hg.add hk).const_mul (2:ℝ)).mono' (a.remainder_meas hp G i).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (show 0 ≤ a.remainderEnergy hp G i t from
    coord_nonneg hp (exp_pos _) i _)]
  exact a.remainder_pointwise hp G i t

#print axioms remainder_integrable
end ClockData
end Helson

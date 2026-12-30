import FamilyTail
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {s : ℝ}

def axisTurn (j : Fin n) (t : ℝ) (i : Fin n) := if i = j then t else 0

theorem axis_cont (j : Fin n) : Continuous (axisTurn j) := by
  apply continuous_pi
  intro i
  by_cases h : i = j <;> simp [axisTurn,h,continuous_const,continuous_id]
  exact continuous_id

theorem axis_symbol (k : Mode n) (j : Fin n) (t : ℝ) :
    mFourier k (angleVector (axisTurn j t)) = fourier (k j) (anglePoint t) := by
  simp only [mFourier,ContinuousMap.coe_mk,angleVector,angle_char]
  rw [Finset.prod_eq_single j]
  · simp [axisTurn]
  · intro i _ h
    simp [axisTurn,h]
  · simp

theorem axis_avg (j : Fin n) (hs : 0 < s) (k : Mode n) :
    (∫ t, ‖1-mFourier k (angleVector (axisTurn j t))‖^2 ∂angleMeasure s) = 2*damping s (k j) := by
  letI := angle_probability hs
  have hi : Integrable (fun t => mFourier k (angleVector (axisTurn j t))) (angleMeasure s) :=
    (integrable_const (1:ℝ)).mono' ((mode_cont k).comp (axis_cont j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (mode_norm k _).le)
  have hr : (∫ t, (mFourier k (angleVector (axisTurn j t))).re ∂angleMeasure s) =
      exp (-s*|(k j : ℝ)|) := by
    refine (integral_re hi).trans ?_
    simp_rw [axis_symbol]; rw [angle_char_int hs]; rfl
  simp_rw [mode_gap]
  have hir : Integrable (fun t => (mFourier k (angleVector (axisTurn j t))).re) (angleMeasure s) := hi.re
  rw [integral_sub (integrable_const _) (hir.const_mul _),integral_const_mul,hr]
  simp [damping,Measure.real]
  ring

variable {f : Phase n → ℂ}
theorem axis_energy (j : Fin n) (hs : 0 < s) (hf : MemLp f 2 volume) :
    (∫ t, rawDiff f (axisTurn j t) ∂angleMeasure s) = 2*bandEnergy s j (hf.toLp f) := by
  letI := angle_probability hs
  let F := fun (k : Mode n) (t : ℝ) =>
    ‖1-mFourier k (angleVector (axisTurn j t))‖^2*‖mFourierCoeff f k‖^2
  have hi (k) : Integrable (F k) (angleMeasure s) := by
    have hc : Continuous (F k) :=
      (((continuous_const.sub ((mode_cont k).comp (axis_cont j))).norm.pow 2).mul continuous_const)
    refine (integrable_const (4*‖mFourierCoeff f k‖^2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with t
    have h := norm_sub_le (1:ℂ) (mFourier k (angleVector (axisTurn j t)))
    rw [norm_one,mode_norm] at h
    unfold F
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (1-mFourier k (angleVector (axisTurn j t)))])
      (sq_nonneg _)
  have he (k) : (∫ t, F k t ∂angleMeasure s) =
      2*(damping s (k j)*‖mFourierCoeff f k‖^2) := by
    unfold F
    rw [integral_mul_const,axis_avg j hs,mul_assoc]
  have hn (k t) : ‖F k t‖ = F k t := Real.norm_of_nonneg (by unfold F; positivity)
  have hb := (spectral_sum (d := fun k : Mode n => damping s (k j)) (fun k =>
    ⟨(damping_bounds hs.le (k j)).1,(damping_bounds hs.le (k j)).2.1⟩) (hf.toLp f)).1
  simp_rw [phase_coeff hf] at hb
  have hm : Summable (fun k => ∫ t, ‖F k t‖ ∂angleMeasure s) := by
    simp_rw [hn,he]
    exact hb.mul_left 2
  have eq (t) : rawDiff f (axisTurn j t) = ∑' k, F k t := (phase_shift_sum hf (angleVector (axisTurn j t))).tsum_eq.symm
  simp_rw [eq]
  rw [← integral_tsum_of_summable_integral_norm hi hm]
  simp_rw [he,bandEnergy,phase_coeff hf,tsum_mul_left]

#print axioms axis_energy
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
variable {p : ℝ} {n : ℕ}

def turnIso (hp : 1 < p) (t : Fin n → ℝ) :
    DiskHilbert n p →ₗᵢ[ℝ] DiskHilbert n p :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (spin_bergman hp t)

def turnOp (hp : 1 < p) (t : Fin n → ℝ) := (turnIso hp t).toContinuousLinearMap

theorem turn_ae (hp : 1 < p) (t : Fin n → ℝ) (G : DiskHilbert n p) :
    ⇑(turnOp hp t G) =ᵐ[bergmanLaw n p] G ∘ spin t :=
  Lp.coeFn_compMeasurePreserving G (spin_bergman hp t)

theorem turn_cancel (hp : 1 < p) (t : Fin n → ℝ) (G : DiskHilbert n p) :
    turnOp hp t (turnOp hp (-t) G) = G := by
  apply Lp.ext
  filter_upwards [turn_ae hp t (turnOp hp (-t) G),
    (spin_bergman hp t).quasiMeasurePreserving.ae (turn_ae hp (-t) G)] with y h k
  exact h.trans (k.trans (congrArg (⇑G) (spin_cancel t y)))

theorem turn_inner (hp : 1 < p) (t : Fin n → ℝ) (G H : DiskHilbert n p) :
    ⟪turnOp hp t G,H⟫ = ⟪G,turnOp hp (-t) H⟫ := by
  have h := (turnIso hp t).inner_map_map G (turnOp hp (-t) H)
  change ⟪turnOp hp t G,turnOp hp t (turnOp hp (-t) H)⟫ = _ at h
  rwa [turn_cancel] at h

theorem turn_mask (hp : 1 < p) (t : Fin (n+1) → ℝ) (i : Fin (n+1))
    (ht : t i = 0) {U : Set ℂ} (hu : MeasurableSet U) (G : DiskHilbert (n+1) p) :
    turnOp hp t (coordCut i hu G) = coordCut i hu (turnOp hp t G) := by
  apply Lp.ext
  let V := (fun y : Fin (n+1) → ℂ => y i) ⁻¹' U
  have h : MeasurableSet V := hu.preimage (measurable_pi_apply i)
  filter_upwards [turn_ae hp t (coordCut i hu G),
    (spin_bergman hp t).quasiMeasurePreserving.ae (mask_ae h G),
    mask_ae h (turnOp hp t G),turn_ae hp t G] with y a b c d
  have e : spin t y i = y i := by simp [spin,ht]
  refine a.trans (b.trans ?_)
  refine Eq.trans ?_ c.symm
  change V.indicator (⇑G) (spin t y) = V.indicator (⇑(turnOp hp t G)) y
  have hv : spin t y ∈ V ↔ y ∈ V := by
    change spin t y i ∈ U ↔ y i ∈ U
    rw [e]
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem (hv.mpr hy),Set.indicator_of_mem hy]
    exact d.symm
  · rw [Set.indicator_of_not_mem (mt hv.mp hy),Set.indicator_of_not_mem hy]

theorem turn_slice (hp : 1 < p) (t : Fin (n+1) → ℝ) (i : Fin (n+1))
    (ht : t i = 0) (e : Lp ℂ 2 (bergman p)) (v : DiskHilbert n p) :
    turnOp hp t (coordSlice hp i e v) =
      coordSlice hp i e (turnOp hp (t ∘ i.succAbove) v) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let r := t ∘ i.succAbove
  have h : ∀ᵐ z ∂(bergman p).prod (bergmanLaw n p),
      turnOp hp r v z.2 = v (spin r z.2) :=
    Measure.quasiMeasurePreserving_snd.ae (turn_ae hp r v)
  have hh : ∀ᵐ y ∂bergmanLaw (n+1) p,
      turnOp hp r v (y ∘ i.succAbove) = v (spin r (y ∘ i.succAbove)) :=
    (extract_preserving hp i).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [turn_ae hp t (coordSlice hp i e v),
    (spin_bergman hp t).quasiMeasurePreserving.ae (coord_ae hp i e v),
    coord_ae hp i e (turnOp hp r v),hh] with y a b c d
  refine a.trans (b.trans (Eq.trans ?_ c.symm))
  have k : spin t y i = y i := by simp [spin,ht]
  rw [d,k]
  rfl
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
variable {p : ℝ} {n : ℕ}

theorem adjoint_turn (hp : 1 < p) (t : Fin (n+1) → ℝ) (i : Fin (n+1))
    (ht : t i = 0) (e : Lp ℂ 2 (bergman p)) (x : DiskHilbert (n+1) p) :
    turnOp hp (t ∘ i.succAbove) ((coordSlice hp i e).adjoint x) =
      (coordSlice hp i e).adjoint (turnOp hp t x) := by
  apply ext_inner_right ℝ
  intro y
  rw [turn_inner,adjoint_inner_left,adjoint_inner_left,turn_inner,
    turn_slice hp (-t) i (by simp [ht])]
  rfl

theorem regular_turn (hp : 1 < p) (t : Fin (n+1) → ℝ) (i : Fin (n+1))
    (ht : t i = 0) (q : CutData p) (x : DiskHilbert (n+1) p) :
    turnOp hp t (q.op hp i x) = q.op hp i (turnOp hp t x) := by
  let a := coordCut (p := p) i q.hs
  let c := coordCut (p := p) i q.ht
  let e := cutMap q.ht q.B
  let A := coordSlice hp i e
  let r := (‖e‖^2 + q.ρ)⁻¹
  change turnOp hp t (a x + q.d • A (r • A.adjoint (c x))) =
    a (turnOp hp t x) + q.d • A (r • A.adjoint (c (turnOp hp t x)))
  unfold a c A
  rw [map_add,map_smul,turn_mask hp t i ht,turn_slice hp t i ht,map_smul,
    adjoint_turn hp t i ht,turn_mask hp t i ht]

theorem turn_short (hp : 1 < p) (t : Fin (n+1) → ℝ) (i : Fin (n+1))
    (ht : t i = 0) (q : CutData p) (x : DiskHilbert (n+1) p) :
    ‖q.op hp i x - turnOp hp t (q.op hp i x)‖^2 ≤ ‖x-turnOp hp t x‖^2 := by
  rw [regular_turn hp t i ht,← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) ((q.ordered hp i).small.short _) 2

#print axioms turn_short
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {p s : ℝ} {n : ℕ}

theorem turn_average (hp : 1 < p) (G : DiskHilbert n p) (t : Fin n → ℝ) :
    let F := fun y => rawDiff (rawSlice (⇑G) y) t
    Integrable F (bergmanLaw n p) ∧
      (∫ y, F y ∂bergmanLaw n p) = ‖G-turnOp hp t G‖^2 := by
  letI := bergman_law_probability n hp
  let g := fun y => G (spin t y)
  have mg : Measurable g := (Lp.stronglyMeasurable G).measurable.comp (spin_bergman hp t).measurable
  have hg : MemLp g 2 (bergmanLaw n p) := (Lp.memLp G).comp_measurePreserving (spin_bergman hp t)
  have md := (Lp.stronglyMeasurable G).measurable.sub mg
  have idiff := (memLp_two_iff_integrable_sq_norm md.aestronglyMeasurable).mp ((Lp.memLp G).sub hg)
  have h := (raw_norm hp md idiff).2
  dsimp only [rawDiff,rawSlice]
  simp_rw [phase_shift]
  refine ⟨h.1,h.2.trans ?_⟩
  rw [lp_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub G (turnOp hp t G),turn_ae hp t G] with y h1 h2
  rw [h1,Pi.sub_apply,h2]
  rfl

theorem axis_meas (G : DiskHilbert n p) (j : Fin n) :
    Measurable (fun z : ℝ × (Fin n → ℂ) => rawDiff (rawSlice (⇑G) z.2) (axisTurn j z.1)) := by
  let a := fun z : (ℝ × (Fin n → ℂ)) × Phase n => phaseSpin z.2 z.1.2
  let b := fun z : (ℝ × (Fin n → ℂ)) × Phase n => spin (axisTurn j z.1.1) (a z)
  have ca : Continuous a := phase_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have cb : Continuous b := by
    apply continuous_pi
    intro i
    have ht : Continuous (fun z : (ℝ × (Fin n → ℂ)) × Phase n => axisTurn j z.1.1 i) :=
      (continuous_apply i).comp ((axis_cont j).comp (continuous_fst.comp continuous_fst))
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ht).mul
      continuous_const)).mul ((continuous_apply i).comp ca)
  have mg := (Lp.stronglyMeasurable G).measurable
  have h := ((mg.comp ca.measurable).sub (mg.comp cb.measurable)).norm.pow_const (2 : ℕ)
  simp only [rawDiff,rawSlice,phase_shift]
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem axis_integral (hp : 1 < p) (hs : 0 < s) (G : DiskHilbert n p) (j : Fin n) :
    let D := fun t => ‖G-turnOp hp (axisTurn j t) G‖^2
    Integrable D (angleMeasure s) ∧ (∫ t, D t ∂angleMeasure s) = 2*coordEnergy p s j G := by
  letI := bergman_law_probability n hp
  letI := angle_probability hs
  let μ := bergmanLaw n p
  let ν := angleMeasure s
  let F := fun t y => rawDiff (rawSlice (⇑G) y) (axisTurn j t)
  let D := fun t => ‖G-turnOp hp (axisTurn j t) G‖^2
  have me : Measurable F.uncurry := axis_meas G j
  have he (t) : (∫ y, F t y ∂μ) = D t := (turn_average hp G (axisTurn j t)).2
  have hi : Integrable D ν := by
    have hm : Measurable D := by
      rw [show D = fun t => ∫ y, F t y ∂μ from funext fun t => (he t).symm]
      exact me.stronglyMeasurable.integral_prod_right.measurable
    apply (integrable_const ((‖G‖+‖G‖)^2)).mono' hm.aestronglyMeasurable
    filter_upwards with t
    unfold D
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans_eq (congrArg (‖G‖ + ·) ((turnIso hp (axisTurn j t)).norm_map G))
  have hf : Integrable F.uncurry (ν.prod μ) := by
    apply (integrable_prod_iff me.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun t => (turn_average hp G (axisTurn j t)).1,?_⟩
    change Integrable (fun t => ∫ y, ‖F t y‖ ∂μ) ν
    have hn (t y) : ‖F t y‖ = F t y :=
      Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)
    simp_rw [hn,he]
    exact hi
  have hh := integral_integral_swap (f := F) hf
  simp_rw [he] at hh
  refine ⟨hi,hh.trans ?_⟩
  rw [coordEnergy,← integral_const_mul]
  apply integral_congr_ae
  have m := (Lp.stronglyMeasurable G).measurable
  have ig := (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp (Lp.memLp G)
  filter_upwards [(raw_norm hp m ig).1] with y hy
  unfold F ν
  simp only [axis_energy j hs hy,bandEnergy,phase_coeff hy,sliceForm]

#print axioms axis_integral
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory
variable {p s : ℝ} {n : ℕ}

theorem cross_energy (hp : 1 < p) (hs : 0 < s) (q : CutData p)
    {i j : Fin (n+1)} (hij : i ≠ j) (G : DiskHilbert (n+1) p) :
    coordEnergy p s j (q.op hp i G) ≤ coordEnergy p s j G := by
  have h := axis_integral hp hs G j
  have k := axis_integral hp hs (q.op hp i G) j
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← h.2,← k.2]
  exact integral_mono k.1 h.1 fun t =>
    turn_short hp (axisTurn j t) i (by simp [axisTurn,hij]) q G

theorem family_tail_of_commute {d : ℝ} (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    (q : Fin (n+1) → CutData p) (G : DiskHilbert (n+1) p)
    (hpp : ∀ i j, i ≠ j → Commute ((q i).op hp i) ((q j).op hp j))
    (hu : ∀ i, ∃ u : DiskHilbert n p, ‖u‖ ≤ 1 ∧
      (q i).ρ = ‖coordCut i (q i).ht (G - coordSlice hp i (q i).B u)‖^2) :
    spinEnergy p s G ≤ (1+d)*((∫ y in {y : Fin (n+1) → ℂ | ∀ i, y i ∈ (q i).keep}ᶜ,
        ‖G y‖^2 ∂bergmanLaw (n+1) p) +
      ((List.finRange (n+1)).map fun i => 2*(q i).d*(q i).ρ).sum) +
      (1+d⁻¹)*∑ j, coordEnergy p s j ((q j).op hp j G) := by
  exact family_tail hp hs hd q G hpp (fun i _ hij => cross_energy hp hs (q i) hij) hu

#print axioms cross_energy
#print axioms family_tail_of_commute
end Helson

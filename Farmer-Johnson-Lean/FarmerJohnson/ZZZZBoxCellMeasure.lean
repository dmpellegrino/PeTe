import FarmerJohnson.ZZZBoxCells

/-! Counting lattice cells through translation-invariant Haar measure. -/
noncomputable section
open scoped BigOperators ENNReal
open Set MeasureTheory

namespace FarmerJohnson.BoxCellMeasure
open LatticeVector BoxCells BoxSegments BoxGradient BoxIntegration BoxContinuous
variable (d L h : ℕ) (q : ℝ≥0∞) [Fact (1≤q)] [Nonempty (Fin d)]

variable [MeasurableSpace (E d q)] [BorelSpace (E d q)]
variable (μ : Measure (E d q)) [Measure.IsAddHaarMeasure μ]

omit [Nonempty (Fin d)] [MeasurableSpace (E d q)] [BorelSpace (E d q)] in
theorem coord_continuous (j : Fin d) : Continuous (fun z : E d q => z j) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul]
  exact PiLp.dist_apply_le u v j

omit [Nonempty (Fin d)] in
theorem cell_measurable (a : Fin d → ℕ) : MeasurableSet (cell d q a) := by
  have he : cell d q a = ⋂ j, (fun z : E d q => z j) ⁻¹' Ico (a j:ℝ) ((a j:ℝ)+1) := by
    ext z; simp [cell]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage (coord_continuous d q j).measurable)

omit [Nonempty (Fin d)] [MeasurableSpace (E d q)] [BorelSpace (E d q)] in
theorem cell_preimage (a : Fin d → ℕ) :
    (fun z : E d q => z+gridPoint d q a) ⁻¹' cell d q a = cell d q 0 := by
  ext z
  simp only [Set.mem_preimage, cell, Set.mem_setOf_eq, PiLp.add_apply, Pi.zero_apply, Nat.cast_zero]
  constructor
  · intro hz j
    have hj := hz j
    change (a j:ℝ)≤z j+(a j:ℝ) ∧ z j+(a j:ℝ)<(a j:ℝ)+1 at hj
    constructor <;> linarith
  · intro hz j
    have hj := hz j
    change (a j:ℝ)≤z j+(a j:ℝ) ∧ z j+(a j:ℝ)<(a j:ℝ)+1
    constructor <;> linarith

omit [Nonempty (Fin d)] in
theorem cell_measure (a : Fin d → ℕ) : μ (cell d q a) = μ (cell d q 0) := by
  have H := (measurePreserving_add_right μ (gridPoint d q a)).measure_preimage
    (cell_measurable d q a).nullMeasurableSet
  change μ ((fun z : E d q => z+gridPoint d q a) ⁻¹' cell d q a) = μ (cell d q a) at H
  rw [cell_preimage] at H
  exact H.symm

omit [BorelSpace (E d q)] in
theorem unit_measure_finite : μ (cell d q 0) ≠ ∞ := by
  have hsub : cell d q 0 ⊆ Metric.closedBall 0 (roundingError d q) := by
    intro z hz
    have hh := cell_rounding_bound d q 0 z hz
    have he : gridPoint d q 0 = 0 := by ext j; change ((0:Fin d → ℕ) j:ℝ)=0; simp
    rw [he] at hh
    exact hh
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

omit [Nonempty (Fin d)] [BorelSpace (E d q)] in
theorem unit_measure_pos : 0<μ (cell d q 0) := by
  let mid : E d q := vec q (fun _ => (1/2:ℝ))
  have hsub : Metric.ball mid (1/2) ⊆ cell d q 0 := by
    intro z hz j
    have hp := (PiLp.dist_apply_le z mid j).trans_lt hz
    change |z j-(1/2:ℝ)| < 1/2 at hp
    obtain ⟨ha,hb⟩ := abs_lt.mp hp
    simp only [Pi.zero_apply,Nat.cast_zero]
    change (0:ℝ)≤z j ∧ z j<0+1
    constructor <;> linarith
  exact (Metric.measure_ball_pos μ mid (by norm_num : (0:ℝ)<1/2)).trans_le (measure_mono hsub)

omit [Nonempty (Fin d)] in
theorem box_measure :
    μ (box d L q) = ((L^d:ℕ):ℝ≥0∞)*μ (cell d q 0) := by
  rw [box_partition, measure_iUnion]
  · simp_rw [cell_measure d q μ]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
  · intro a b hab
    apply cells_disjoint d q
    intro he
    apply hab
    funext j
    exact Fin.ext (congrFun he j)
  · exact fun a => cell_measurable d q _

theorem box_measure_finite : μ (box d L q) ≠ ∞ := by
  rw [box_measure]
  exact ENNReal.mul_ne_top (by simp) (unit_measure_finite d q μ)

omit [Fact (1≤q)] [Nonempty (Fin d)] [MeasurableSpace (E d q)] [BorelSpace (E d q)] in
theorem strip_subset_box (i : Fin d) : strip d L h q i ⊆ box d L q := fun _ hz => hz.1

theorem strip_measure_finite (i : Fin d) : μ (strip d L h q i) ≠ ∞ :=
  ((measure_mono (strip_subset_box d L h q i)).trans_lt (lt_top_iff_ne_top.mpr (box_measure_finite d L q μ))).ne

omit [Nonempty (Fin d)] [Measure.IsAddHaarMeasure μ] in
theorem strip_integral_partition (i : Fin d) (f : E d q → ℝ)
    (hf : IntegrableOn f (strip d L h q i) μ) :
    (∫ z in strip d L h q i, f z ∂μ) =
      ∑ a : Starts d L h i, ∫ z in cell d q (start d L h i a), f z ∂μ := by
  rw [strip_partition d L h q i] at hf ⊢
  rw [integral_iUnion (fun a => cell_measurable d q _) _ hf, tsum_fintype]
  intro a b hab
  exact cells_disjoint d q _ _ (fun he => hab (cell_start_injective d L h i he))

end FarmerJohnson.BoxCellMeasure

#print axioms FarmerJohnson.BoxCellMeasure.cell_measure
#print axioms FarmerJohnson.BoxCellMeasure.unit_measure_finite
#print axioms FarmerJohnson.BoxCellMeasure.unit_measure_pos
#print axioms FarmerJohnson.BoxCellMeasure.box_measure
#print axioms FarmerJohnson.BoxCellMeasure.strip_integral_partition

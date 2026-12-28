import FarmerJohnson.ZZZZBoxCellMeasure
import FarmerJohnson.BoxMinkowski

/-! Restoration of the lattice scalar bound from the genuine continuous
box estimate and exact cell normalization. -/
noncomputable section
open scoped BigOperators ENNReal
open Set MeasureTheory

namespace FarmerJohnson.BoxScalar
open LatticeVector BoxCells BoxSegments BoxGradient BoxIntegration BoxContinuous BoxCellMeasure BoxMinkowski
variable (d L h : ℕ) (q : ℝ≥0∞) [Fact (1≤q)] [Nonempty (Fin d)]
variable [MeasurableSpace (E d q)] [BorelSpace (E d q)]
variable (μ : Measure (E d q)) [hμ : Measure.IsAddHaarMeasure μ]

def scalarIncrement (g : E d q → ℝ) (t : Tests d L h) : ℝ :=
  |g (finishPoint d L h q t.1 t.2)-g (startPoint d L h q t.1 t.2)|

def cellMean (g : E d q → ℝ) (p : ℝ) (t : Tests d L h) : ℝ :=
  (∫ z in cell d q (start d L h t.1 t.2), |BoxTelescoping.diff g (coordinate q t.1) h z|^p ∂μ) /
    (μ (cell d q 0)).toReal

omit [Nonempty (Fin d)] [BorelSpace (E d q)] hμ in
theorem cellMean_nonneg (g : E d q → ℝ) (p : ℝ) (t : Tests d L h) :
    0≤cellMean d L h q μ g p t :=
  div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) ENNReal.toReal_nonneg

theorem cellMean_approx (g : E d q → ℝ) (hg : LipschitzWith 1 g)
    (p : ℝ) (hp : 1≤p) (hh : 0<h) (t : Tests d L h) :
    scalarIncrement d L h q g t ≤ (cellMean d L h q μ g p t)^(1/p)+2*roundingError d q := by
  have hp0 : 0<p := by linarith
  have hR : 0≤roundingError d q := by unfold roundingError; split <;> positivity
  let a := scalarIncrement d L h q g t
  let r := 2*roundingError d q
  change a≤(cellMean d L h q μ g p t)^(1/p)+r
  by_cases har : a≤r
  · exact har.trans (by have H := Real.rpow_nonneg (cellMean_nonneg d L h q μ g p t) (1/p); linarith)
  · have har' : 0<a-r := sub_pos.mpr (lt_of_not_ge har)
    let S := cell d q (start d L h t.1 t.2)
    have hS : μ S = μ (cell d q 0) := cell_measure d q μ _
    have hSfinite : μ S ≠ ∞ := hS.trans_ne (unit_measure_finite d q μ)
    letI : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hSfinite⟩
    have hC : 0<(μ (cell d q 0)).toReal :=
      ENNReal.toReal_pos (unit_measure_pos d q μ).ne' (unit_measure_finite d q μ)
    have hb : (∫ _z in S, (a-r)^p ∂μ) ≤
        ∫ z in S, |BoxTelescoping.diff g (coordinate q t.1) h z|^p ∂μ := by
      apply setIntegral_mono_on
      · exact integrable_const _
      · exact integrable_diffPower μ g hg _ (coordinate_norm_le q t.1) _ p (by exact_mod_cast hh) hp0.le S hSfinite
      · exact cell_measurable d q _
      · intro z hz
        apply Real.rpow_le_rpow har'.le _ hp0.le
        have H := cell_increment_error d L h q g hg t.1 t.2 z hz
        change a≤|BoxTelescoping.diff g (coordinate q t.1) h z|+r at H
        linarith
    have hI : (a-r)^p≤cellMean d L h q μ g p t := by
      unfold cellMean
      rw [le_div_iff₀ hC]
      simpa [integral_const,Measure.real,Measure.restrict_apply_univ,hS, mul_comm] using hb
    have H := Real.rpow_le_rpow (Real.rpow_nonneg har'.le _) hI (show 0≤1/p by positivity)
    rw [← Real.rpow_mul har'.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at H
    linarith

theorem cellMean_energy (g : E d q → ℝ) (hg : LipschitzWith 1 g)
    (p : ℝ) (hp : 1≤p) (hh : 0<h) (hL : h≤L)
    (hgrad : ∀ x, ∑ i, |gradient q g x i|^p≤1) :
    ∑ t : Tests d L h, mass d L * cellMean d L h q μ g p t ≤ (h:ℝ)^p := by
  have hLpos : 0<L := hh.trans_le hL
  have hC : 0<(μ (cell d q 0)).toReal :=
    ENNReal.toReal_pos (unit_measure_pos d q μ).ne' (unit_measure_finite d q μ)
  have hpos : 0<(h:ℝ) := by exact_mod_cast hh
  have H := continuous_box_bound q μ g hg h p hpos hp (box d L q)
    (box_measure_finite d L q μ) (strip d L h q) (strip_measure_finite d L h q μ)
    (fun i t ht ht' => strip_translate_subset d L h q i t ht ht' hL) hgrad
  have hnorm : (μ (box d L q)).toReal = (L:ℝ)^d * (μ (cell d q 0)).toReal := by
    rw [box_measure, ENNReal.toReal_mul]
    simp
  rw [hnorm] at H
  have he (i : Fin d) :
      (∫ z in strip d L h q i, |BoxTelescoping.diff g (coordinate q i) h z|^p ∂μ) =
        ∑ a : Starts d L h i, ∫ z in cell d q (start d L h i a),
          |BoxTelescoping.diff g (coordinate q i) h z|^p ∂μ :=
    strip_integral_partition d L h q μ i _ (integrable_diffPower μ g hg _ (coordinate_norm_le q i)
      _ _ hpos (by linarith) _ (strip_measure_finite d L h q μ i))
  simp_rw [he] at H
  have Hsigma : (∑ t : Tests d L h, ∫ z in cell d q (start d L h t.1 t.2),
      |BoxTelescoping.diff g (coordinate q t.1) h z|^p ∂μ) ≤
      (h:ℝ)^p*((L:ℝ)^d*(μ (cell d q 0)).toReal) := by
    rw [Fintype.sum_sigma]
    exact H
  have hLp : 0<(L:ℝ)^d := pow_pos (by exact_mod_cast hLpos) _
  have hmass : mass d L = ((L:ℝ)^d)⁻¹ := by
    unfold mass
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  simp only [cellMean,hmass]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div,← Finset.mul_sum]
  apply (div_le_iff₀ hC).mpr
  have H' := mul_le_mul_of_nonneg_left Hsigma (inv_nonneg.mpr hLp.le)
  convert H' using 1
  field_simp [ne_of_gt hLp]
  ring

include μ hμ in
/-- The actual scalar bound of the lattice box lemma for global scalar
contractions; the restriction-to-box version uses McShane extension. -/
theorem scalar_box_bound (g : E d q → ℝ) (hg : LipschitzWith 1 g)
    (p : ℝ) (hp : 1≤p) (hh : 0<h) (hL : h≤L)
    (hgrad : ∀ x, ∑ i, |gradient q g x i|^p≤1) :
    (∑ t : Tests d L h, mass d L * scalarIncrement d L h q g t ^ p)^(1/p) ≤
      h+2*roundingError d q*((d:ℝ)*(1-(h:ℝ)/L))^(1/p) := by
  have hR : 0≤roundingError d q := by unfold roundingError; split <;> positivity
  have H := weighted_root_bound (fun _ : Tests d L h => mass d L) (scalarIncrement d L h q g)
    (cellMean d L h q μ g p) (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ => abs_nonneg _) (cellMean_nonneg d L h q μ g p) p
    (2*roundingError d q) (h:ℝ) hp (by positivity) (Nat.cast_nonneg _)
    (cellMean_approx d L h q μ g hg p hp hh) (cellMean_energy d L h q μ g hg p hp hh hL hgrad)
  rwa [total_mass d L h (hh.trans_le hL) hL] at H

end FarmerJohnson.BoxScalar

#print axioms FarmerJohnson.BoxScalar.cellMean_approx
#print axioms FarmerJohnson.BoxScalar.cellMean_energy
#print axioms FarmerJohnson.BoxScalar.scalar_box_bound

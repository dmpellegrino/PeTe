import FarmerJohnson.FiniteDimensionalClassification
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Countably many disjoint positive finite-measure sets give a
contractive linear retraction of actual Bochner L₁ onto scalar ℓ₁. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ContDiff
namespace FarmerJohnson.DR
open Summing BlockGluing

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (E : ℕ → Set Ω) (hE : ∀ j, MeasurableSet (E j))
variable (hfinite : ∀ j, μ (E j) ≠ ⊤) (hpositive : ∀ j, μ (E j) ≠ 0)
variable (hdis : Pairwise (fun i j => Disjoint (E i) (E j)))

abbrev MeasureL1 := Lp ℝ 1 μ

def unitIndicator (j : ℕ) : MeasureL1 μ :=
  indicatorConstLp 1 (hE j) (hfinite j) (μ.real (E j))⁻¹

include hpositive in
theorem unitIndicator_norm (j : ℕ) : ‖unitIndicator μ E hE hfinite j‖ = 1 := by
  have hpos : 0 < μ.real (E j) := ENNReal.toReal_pos (hpositive j) (hfinite j)
  rw [unitIndicator,norm_indicatorConstLp (by norm_num : (1:ENNReal)≠0) (by norm_num : (1:ENNReal)≠⊤),
    Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),ENNReal.toReal_one,one_div_one,Real.rpow_one,
    inv_mul_cancel₀ hpos.ne']

def readCoord (f : MeasureL1 μ) (j : ℕ) : ℝ := ∫ x in E j, f x ∂μ

theorem readCoord_bound (f : MeasureL1 μ) (j : ℕ) :
    ‖readCoord μ E f j‖ ≤ ∫ x in E j, ‖f x‖ ∂μ :=
  norm_integral_le_integral_norm _

include hE hdis in
theorem readCoord_summable (f : MeasureL1 μ) : Summable (fun j => ‖readCoord μ E f j‖) := by
  have hs := (hasSum_integral_iUnion hE hdis (L1.integrable_coeFn f).norm.integrableOn).summable
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (readCoord_bound μ E f) hs

def read (f : MeasureL1 μ) : RealL1 :=
  ⟨readCoord μ E f,memℓp_gen (by
    simpa only [ENNReal.toReal_one,Real.rpow_one] using readCoord_summable μ E hE hdis f)⟩

theorem read_norm_le (f : MeasureL1 μ) : ‖read μ E hE hdis f‖ ≤ ‖f‖ := by
  have hs := hasSum_integral_iUnion hE hdis (L1.integrable_coeFn f).norm.integrableOn
  rw [← (norm_hasSum (read μ E hE hdis f)).tsum_eq,L1.norm_eq_integral_norm]
  change (∑' j, ‖readCoord μ E f j‖) ≤ _
  calc
    _ ≤ ∑' j, ∫ x in E j, ‖f x‖ ∂μ :=
      Summable.tsum_mono (readCoord_summable μ E hE hdis f) hs.summable (readCoord_bound μ E f)
    _ = ∫ x in ⋃ j, E j, ‖f x‖ ∂μ := hs.tsum_eq
    _ ≤ _ := setIntegral_le_integral (L1.integrable_coeFn f).norm (Filter.Eventually.of_forall (fun _ => norm_nonneg _))

theorem readCoord_add (f g : MeasureL1 μ) (j : ℕ) :
    readCoord μ E (f+g) j = readCoord μ E f j + readCoord μ E g j := by
  unfold readCoord
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))]
  exact integral_add (L1.integrable_coeFn f).integrableOn (L1.integrable_coeFn g).integrableOn

theorem readCoord_smul (r : ℝ) (f : MeasureL1 μ) (j : ℕ) :
    readCoord μ E (r • f) j = r • readCoord μ E f j := by
  unfold readCoord
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul r f))]
  exact integral_smul r _

def readCLM : MeasureL1 μ →L[ℝ] RealL1 :=
  (show MeasureL1 μ →ₗ[ℝ] RealL1 from
    { toFun := read μ E hE hdis
      map_add' := by intro f g; apply lp.ext; funext j; exact readCoord_add μ E f g j
      map_smul' := by intro r f; apply lp.ext; funext j; exact readCoord_smul μ E r f j }).mkContinuous 1
    (fun f => by rw [one_mul]; exact read_norm_le μ E hE hdis f)

theorem readCLM_apply (f : MeasureL1 μ) (j : ℕ) :
    readCLM μ E hE hdis f j = readCoord μ E f j := rfl

theorem readCLM_lipschitz : LipschitzWith 1 (readCLM μ E hE hdis) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact read_norm_le μ E hE hdis _

include hpositive in
theorem write_summable (c : RealL1) :
    Summable (fun j => c j • unitIndicator μ E hE hfinite j) := by
  apply Summable.of_norm
  simpa only [norm_smul,unitIndicator_norm μ E hE hfinite hpositive,mul_one]
    using (norm_hasSum c).summable

def write (c : RealL1) : MeasureL1 μ := ∑' j, c j • unitIndicator μ E hE hfinite j

include hpositive in
theorem write_norm_le (c : RealL1) : ‖write μ E hE hfinite c‖ ≤ ‖c‖ := by
  have hs : Summable (fun j => ‖c j • unitIndicator μ E hE hfinite j‖) := by
    simpa only [norm_smul,unitIndicator_norm μ E hE hfinite hpositive,mul_one] using (norm_hasSum c).summable
  apply (norm_tsum_le_tsum_norm hs).trans
  rw [← (norm_hasSum c).tsum_eq]
  simp only [norm_smul,unitIndicator_norm μ E hE hfinite hpositive,mul_one,le_refl]

def writeCLM : RealL1 →L[ℝ] MeasureL1 μ :=
  (show RealL1 →ₗ[ℝ] MeasureL1 μ from
    { toFun := write μ E hE hfinite
      map_add' := by
        intro c d
        simp only [write,lp.coeFn_add,Pi.add_apply,add_smul]
        exact (Summable.tsum_add (write_summable μ E hE hfinite hpositive c)
          (write_summable μ E hE hfinite hpositive d))
      map_smul' := by
        intro r c
        simp only [write,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_smul,RingHom.id_apply]
        exact tsum_const_smul'' r }).mkContinuous 1
    (fun c => by rw [one_mul]; exact write_norm_le μ E hE hfinite hpositive c)

theorem writeCLM_lipschitz : LipschitzWith 1 (writeCLM μ E hE hfinite hpositive) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact write_norm_le μ E hE hfinite hpositive _

include hpositive in
theorem read_unitIndicator (j : ℕ) :
    readCLM μ E hE hdis (unitIndicator μ E hE hfinite j) = lp.single 1 j 1 := by
  apply lp.ext
  funext i
  rw [readCLM_apply,readCoord,unitIndicator,setIntegral_indicatorConstLp (hE i) (hE j) (hfinite j)]
  by_cases h : i=j
  · subst i
    have hμne : μ.real (E j) ≠ 0 := (ENNReal.toReal_pos (hpositive j) (hfinite j)).ne'
    rw [inter_self,smul_eq_mul,mul_inv_cancel₀ hμne,
      lp.single_apply,Pi.single_eq_same]
  · have hd : E j ∩ E i = ∅ := Set.disjoint_iff_inter_eq_empty.mp (hdis (Ne.symm h))
    rw [hd,measureReal_empty,zero_smul,lp.single_apply_ne _ _ _ h]

theorem read_write (c : RealL1) :
    readCLM μ E hE hdis (writeCLM μ E hE hfinite hpositive c) = c := by
  change readCLM μ E hE hdis (∑' j, c j • unitIndicator μ E hE hfinite j) = c
  rw [ContinuousLinearMap.map_tsum _ (write_summable μ E hE hfinite hpositive c)]
  simp only [map_smul,read_unitIndicator μ E hE hfinite hpositive hdis,← lp.single_smul,smul_eq_mul,mul_one]
  exact (lp.hasSum_single (by norm_num : (1:ENNReal) ≠ ⊤) c).tsum_eq

include E hE hfinite hpositive hdis in
theorem exists_measuredL1_smooth_failure {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ F : MeasureL1 μ → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ :=
  exists_smooth_compact_failure_of_L1_retract (readCLM μ E hE hdis)
    (writeCLM μ E hE hfinite hpositive) (readCLM_lipschitz μ E hE hdis)
    (writeCLM_lipschitz μ E hE hfinite hpositive) (read_write μ E hE hfinite hpositive hdis) hY

#print axioms FarmerJohnson.DR.unitIndicator_norm
#print axioms FarmerJohnson.DR.readCoord_bound
#print axioms FarmerJohnson.DR.readCoord_summable
#print axioms FarmerJohnson.DR.read_norm_le
#print axioms FarmerJohnson.DR.readCoord_add
#print axioms FarmerJohnson.DR.readCoord_smul
#print axioms FarmerJohnson.DR.readCLM_apply
#print axioms FarmerJohnson.DR.readCLM_lipschitz
#print axioms FarmerJohnson.DR.write_summable
#print axioms FarmerJohnson.DR.write_norm_le
#print axioms FarmerJohnson.DR.writeCLM_lipschitz
#print axioms FarmerJohnson.DR.read_unitIndicator
#print axioms FarmerJohnson.DR.read_write
#print axioms FarmerJohnson.DR.exists_measuredL1_smooth_failure
end FarmerJohnson.DR

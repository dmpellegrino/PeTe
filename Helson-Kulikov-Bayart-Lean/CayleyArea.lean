import CayleyMap
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

def xy (p : ℝ × ℝ) : ℂ := Complex.equivRealProdCLM.symm p

theorem cay_area {g : ℂ → ℝ} (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    {c d l u : ℝ} (hc : 0 < c) (hb : cayBox g c d l u)
    (F : ℂ → ℝ) (hf : ∀ z ∉ tsupport g, F z = 0) :
    (∫ z, F z ∂diskArea) =
      ∫ p in stripBox c d l u, ‖cayD (xy p)‖^2 * F (cay (xy p)) ∂(volume.prod volume) := by
  let e := Complex.measurableEquivRealProd
  let R := stripBox c d l u
  let S := e ⁻¹' R
  have mr : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have ms : MeasurableSet S := e.measurable mr
  have pos : ∀ z ∈ S, 0 < z.re := fun _ hz => hc.trans_le hz.1.1
  have inj : InjOn cay S := by
    intro z hz w hw he
    rw [← cay_inv (cay_ne (pos z hz)),he,cay_inv (cay_ne (pos w hw))]
  have cover : tsupport g ⊆ cay '' S := by
    intro z hz
    exact ⟨cay z,⟨Ioo_subset_Icc_self (hb z hz).1,Ioo_subset_Icc_self (hb z hz).2⟩,
      cay_inv (cay_ball_ne (by simpa using hs hz))⟩
  let A := fun z => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (cayD z)).restrictScalars ℝ
  have hd : ∀ z ∈ S, HasFDerivWithinAt cay (A z) S z :=
    fun z hz => ((cay_deriv (pos z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have H := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℂ) ms hd inj F
  unfold diskArea
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
    hf z (fun h => hz (Metric.ball_subset_closedBall (hs h)))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cay '' S)
      (fun z hz => hf z (fun h => hz (cover h))),H]
  let G := fun p => ‖cayD (xy p)‖^2 * F (cay (xy p))
  change _ = ∫ p in R, G p ∂(volume : Measure (ℝ × ℝ))
  rw [← integral_indicator mr,← Complex.volume_preserving_equiv_real_prod.integral_comp
    e.measurableEmbedding,← integral_indicator ms]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz,indicator_of_mem (show e z ∈ R from hz)]
    dsimp only [A]
    rw [complex_det,abs_of_nonneg (sq_nonneg _),smul_eq_mul]
    rfl
  rw [indicator_of_not_mem hz,indicator_of_not_mem (show e z ∉ R from hz)]

#print axioms cay_area
end Helson

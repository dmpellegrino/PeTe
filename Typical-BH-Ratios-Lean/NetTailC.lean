import BoxC
import PointC
namespace TypicalBH
open MeasureTheory Real Radial Set TypicalBH.Small
variable {n : ℕ}
theorem planarTailC {s : ℝ} (hs : 0 ≤ s) :
    complexGaussian.real {z | s < ‖z‖} = exp (-(s^2)) := by
  have h := cdf gaussian_unitExp (sq_nonneg s)
  change (∫ v, (Iic (s^2)).indicator 1 v ∂complexGaussian.map (fun z : ℂ => ‖z‖^2)) = _ at h
  rw [integral_indicator_one measurableSet_Iic, measureReal_def, Measure.map_apply (by fun_prop)
    measurableSet_Iic] at h
  have he : (fun z : ℂ => ‖z‖^2) ⁻¹' (Iic (s^2)) = {z | ‖z‖ ≤ s} := by
    ext z
    exact sq_le_sq₀ (norm_nonneg _) hs
  rw [he] at h
  have hc : {z : ℂ | s < ‖z‖} = {z : ℂ | ‖z‖ ≤ s}ᶜ := by ext; simp
  rw [hc, probReal_compl_eq_one_sub (measurableSet_le measurable_norm measurable_const),
    measureReal_def, h]
  ring

theorem boxTailC (m : ℕ) (θ : BoxC n) {s : ℝ} (hs : 0 ≤ s) :
    (gaussian (Coeff (full m (n+1)))).real {a | s < ‖boxField θ a‖} = exp (-(s^2)) := by
  have h := boxUnit m θ
  unfold boxField fieldC at h
  rw [linearIsoC] at h
  have law := unitLawC _ _ h
  have hm : Measurable (fun a : Coeff (full m (n+1)) => boxField θ a) := by
    unfold boxField fieldC
    fun_prop
  have hp := planarTailC hs
  unfold boxField fieldC at hm
  rw [measureReal_def, ← law, Measure.map_apply hm (measurableSet_lt measurable_const measurable_norm)] at hp
  exact hp

theorem netTailC (m : ℕ) (G : Finset (BoxC n)) {s : ℝ} (hs : 0 ≤ s) :
    (gaussian (Coeff (full m (n+1)))).real {a | ∃ θ ∈ G, s < ‖boxField θ a‖} ≤
      G.card * exp (-(s^2)) := by
  let E := fun θ : BoxC n => {a : Coeff (full m (n+1)) | s < ‖boxField θ a‖}
  have h : {a : Coeff (full m (n+1)) | ∃ θ ∈ G, s < ‖boxField θ a‖} = ⋃ θ ∈ G, E θ := by
    ext; simp [E]
  rw [h]
  refine (measureReal_biUnion_finset_le G E).trans_eq ?_
  simp only [E, boxTailC m _ hs, Finset.sum_const, nsmul_eq_mul]
#print axioms planarTailC
#print axioms boxTailC
#print axioms netTailC
end TypicalBH


import FarmerJohnson.BoxTelescoping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-! The finite-step continuous box estimate with translation-invariant
measure. It does not require an absolute continuity theorem on lines. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter

namespace FarmerJohnson.BoxIntegration
open BoxTelescoping
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def slopePower (g : E → ℝ) (v : E) (t p : ℝ) (x : E) : ℝ :=
  |slope g v t x|^p

omit [MeasurableSpace E] [BorelSpace E] in
theorem slopePower_continuous (g : E → ℝ) (hg : LipschitzWith 1 g)
    (v : E) (t p : ℝ) (hp : 0≤p) : Continuous (slopePower g v t p) := by
  unfold slopePower BoxTelescoping.slope diff
  exact (((hg.continuous.comp (continuous_id.add continuous_const)).sub hg.continuous).div_const t).abs.rpow_const
    (fun _ => Or.inr hp)

omit [MeasurableSpace E] [BorelSpace E] in
theorem slopePower_nonneg (g : E → ℝ) (v : E) (t p : ℝ) (x : E) :
    0≤slopePower g v t p x := Real.rpow_nonneg (abs_nonneg _) _

omit [MeasurableSpace E] [BorelSpace E] in
theorem slopePower_le_one (g : E → ℝ) (hg : LipschitzWith 1 g) (v : E)
    (hv : ‖v‖≤1) (t p : ℝ) (ht : 0<t) (hp : 0≤p) (x : E) :
    slopePower g v t p x ≤ 1 :=
  Real.rpow_le_one (abs_nonneg _) (slope_bound g hg v hv t ht x) hp

variable (μ : Measure E)

omit [NormedSpace ℝ E] in
theorem integrableOn_bounded (f : E → ℝ) (hf : Continuous f) (s : Set E)
    (hs : μ s ≠ ∞) (B : ℝ) (hb : ∀ x, ‖f x‖≤B) : IntegrableOn f s μ := by
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hs⟩
  exact (integrable_const B).mono' hf.measurable.aestronglyMeasurable (ae_of_all _ hb)

theorem integrable_slopePower (g : E → ℝ) (hg : LipschitzWith 1 g) (v : E)
    (hv : ‖v‖≤1) (t p : ℝ) (ht : 0<t) (hp : 0≤p) (s : Set E)
    (hs : μ s ≠ ∞) (w : E) :
    IntegrableOn (fun x => slopePower g v t p (x+w)) s μ := by
  apply integrableOn_bounded μ _ ((slopePower_continuous g hg v t p hp).comp
    (continuous_id.add continuous_const)) s hs 1
  intro x
  change ‖slopePower g v t p (x+w)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (slopePower_nonneg _ _ _ _ _)]
  exact slopePower_le_one g hg v hv t p ht hp _

theorem integrable_diffPower (g : E → ℝ) (hg : LipschitzWith 1 g) (v : E)
    (hv : ‖v‖≤1) (t p : ℝ) (ht : 0<t) (hp : 0≤p) (s : Set E)
    (hs : μ s ≠ ∞) : IntegrableOn (fun x => |diff g v t x|^p) s μ := by
  have he (x : E) : |diff g v t x|^p = t^p*slopePower g v t p x := by
    unfold slopePower BoxTelescoping.slope
    rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg _) ht.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos ht p)]
  simp_rw [he]
  exact (by simpa using integrable_slopePower μ g hg v hv t p ht hp s hs 0 :
    IntegrableOn (slopePower g v t p) s μ).const_mul _

variable [Measure.IsAddRightInvariant μ]

/-- Translation of the domain is exactly change of variables, followed
by monotonicity into the enclosing box. -/
theorem translated_slopeIntegral_le (g : E → ℝ) (hg : LipschitzWith 1 g)
    (v : E) (hv : ‖v‖≤1) (t p : ℝ) (ht : 0<t) (hp : 0≤p)
    (V B : Set E) (hB : μ B ≠ ∞) (w : E)
    (hsub : (fun x : E => x+w) '' V ⊆ B) :
    (∫ x in V, slopePower g v t p (x+w) ∂μ) ≤
      ∫ x in B, slopePower g v t p x ∂μ := by
  let e : E ≃ᵐ E := MeasurableEquiv.addRight w
  have he : MeasurePreserving e μ μ := measurePreserving_add_right μ w
  have H := he.setIntegral_image_emb e.measurableEmbedding (slopePower g v t p) V
  change (∫ y in (fun x : E => x+w) '' V, slopePower g v t p y ∂μ) =
    ∫ x in V, slopePower g v t p (x+w) ∂μ at H
  rw [← H]
  apply setIntegral_mono_set
  · simpa using integrable_slopePower μ g hg v hv t p ht hp B hB 0
  · exact ae_of_all _ (slopePower_nonneg _ _ _ _)
  · exact ae_of_all _ hsub

/-- For every positive n, the long increment integral is controlled by
h^p times the integral of the p-th power of the short slopes. -/
theorem longIntegral_le_short (g : E → ℝ) (hg : LipschitzWith 1 g)
    (v : E) (hv : ‖v‖≤1) (h p : ℝ) (hh : 0<h) (hp : 1≤p)
    (V B : Set E) (hV : μ V ≠ ∞) (hB : μ B ≠ ∞)
    (n : ℕ) (hn : 0<n)
    (hsub : ∀ k ∈ Finset.range n, (fun x : E => x+((k:ℝ)*(h/n)) • v) '' V ⊆ B) :
    (∫ x in V, |diff g v h x|^p ∂μ) ≤
      h^p * ∫ x in B, slopePower g v (h/n) p x ∂μ := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have ht : 0<h/(n:ℝ) := div_pos hh hn'
  let F (k : ℕ) (x : E) := slopePower g v (h/n) p (x+((k:ℝ)*(h/n)) • v)
  have hF (k : ℕ) : Integrable (F k) (μ.restrict V) :=
    integrable_slopePower μ g hg v hv _ _ ht (by linarith) V hV _
  have hFsum : Integrable (fun x => ∑ k ∈ Finset.range n, F k x) (μ.restrict V) :=
    integrable_finset_sum _ (fun k _ => hF k)
  calc
    _ ≤ ∫ x in V, (h^p/(n:ℝ)) * ∑ k ∈ Finset.range n, F k x ∂μ := by
      apply integral_mono
      · exact integrable_diffPower μ g hg v hv h p hh (by linarith) V hV
      · exact hFsum.const_mul _
      · intro x
        exact normalized_diff_powered_le g v h p hh hp x n hn
    _ = h^p/(n:ℝ) * ∑ k ∈ Finset.range n, ∫ x in V, F k x ∂μ := by
      rw [integral_const_mul, integral_finset_sum _ (fun k _ => hF k)]
    _ ≤ h^p/(n:ℝ) * ∑ _k ∈ Finset.range n, ∫ x in B, slopePower g v (h/n) p x ∂μ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k hk
      exact translated_slopeIntegral_le μ g hg v hv _ _ ht (by linarith) V B hB _ (hsub k hk)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring

end FarmerJohnson.BoxIntegration

#print axioms FarmerJohnson.BoxIntegration.slopePower_le_one
#print axioms FarmerJohnson.BoxIntegration.translated_slopeIntegral_le
#print axioms FarmerJohnson.BoxIntegration.longIntegral_le_short

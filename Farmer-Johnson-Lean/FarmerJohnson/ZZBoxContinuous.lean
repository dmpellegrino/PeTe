import FarmerJohnson.ZBoxIntegration
import FarmerJohnson.BoxGradient
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! The continuous box estimate, obtained by finite-step Jensen,
translation invariance, Rademacher's theorem and dominated convergence. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set Filter Topology

namespace FarmerJohnson.BoxContinuous
open LatticeVector BoxGradient BoxIntegration BoxTelescoping
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (q : ℝ≥0∞) [Fact (1≤q)]

theorem step_tendsto (h : ℝ) (hh : 0<h) :
    Tendsto (fun n : ℕ => h/((n+1:ℕ):ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(tendsto_const_div_atTop_nhds_zero_nat h).comp (tendsto_add_atTop_nat 1), ?_⟩
  exact Eventually.of_forall fun n => (div_pos hh (by positivity) : 0<h/((n+1:ℕ):ℝ))

theorem slopePower_tendsto (g : Vec q ι → ℝ) (x : Vec q ι) (i : ι)
    (hg : DifferentiableAt ℝ g x) (h p : ℝ) (hh : 0<h) (hp : 0≤p) :
    Tendsto (fun n : ℕ => slopePower g (coordinate q i) (h/((n+1:ℕ):ℝ)) p x)
      atTop (𝓝 (|gradient q g x i|^p)) := by
  have hd := (hg.hasFDerivAt.hasLineDerivAt (coordinate q i)).tendsto_slope_zero_right
  have hd' := hd.comp (step_tendsto h hh)
  have hs : Tendsto (fun n : ℕ => BoxTelescoping.slope g (coordinate q i) (h/((n+1:ℕ):ℝ)) x)
      atTop (𝓝 (gradient q g x i)) := by
    simpa [BoxTelescoping.slope, diff, gradient, smul_eq_mul, div_eq_mul_inv, mul_comm, Function.comp_def] using hd'
  exact ((Real.continuous_rpow_const hp).continuousAt.tendsto.comp hs.abs)

variable [MeasurableSpace (Vec q ι)] [BorelSpace (Vec q ι)]
variable (μ : Measure (Vec q ι)) [Measure.IsAddHaarMeasure μ]

/-- No differentiability assumption on g: Rademacher supplies the ae
convergence of the bounded short slopes. -/
theorem integratedSlope_tendsto (g : Vec q ι → ℝ) (hg : LipschitzWith 1 g)
    (h p : ℝ) (hh : 0<h) (hp : 0≤p) (B : Set (Vec q ι)) (hB : μ B ≠ ∞) :
    Tendsto (fun n : ℕ => ∫ x in B, ∑ i, slopePower g (coordinate q i) (h/((n+1:ℕ):ℝ)) p x ∂μ)
      atTop (𝓝 (∫ x in B, ∑ i, |gradient q g x i|^p ∂μ)) := by
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hB⟩
  apply tendsto_integral_of_dominated_convergence (fun _ : Vec q ι => (Fintype.card ι:ℝ))
  · intro n
    exact (continuous_finset_sum _ (fun i _ => slopePower_continuous g hg (coordinate q i) _ _ hp)).measurable.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => slopePower_nonneg _ _ _ _ _)]
      calc
        _ ≤ ∑ _ : ι, (1:ℝ) := Finset.sum_le_sum fun i _ =>
          slopePower_le_one g hg _ (coordinate_norm_le q i) _ _ (div_pos hh (by positivity)) hp x
        _ = _ := by simp)
  · have hdiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := hg.ae_differentiableAt
    filter_upwards [ae_mono Measure.restrict_le_self hdiff] with x hx
    exact tendsto_finset_sum _ (fun i _ => slopePower_tendsto q g x i hx h p hh hp)

/-- General enclosing box continuous estimate. The geometric condition
says that every intermediate translate lies in B. -/
theorem continuous_box_bound (g : Vec q ι → ℝ) (hg : LipschitzWith 1 g)
    (h p : ℝ) (hh : 0<h) (hp : 1≤p) (B : Set (Vec q ι)) (hB : μ B ≠ ∞)
    (V : ι → Set (Vec q ι)) (hV : ∀ i, μ (V i) ≠ ∞)
    (hsub : ∀ i t, 0≤t → t≤h →
      (fun x : Vec q ι => x+t • coordinate q i) '' V i ⊆ B)
    (hgrad : ∀ x, ∑ i, |gradient q g x i|^p ≤ 1) :
    (∑ i, ∫ x in V i, |diff g (coordinate q i) h x|^p ∂μ) ≤ h^p*(μ B).toReal := by
  letI : IsFiniteMeasure (μ.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hB⟩
  have hN (n : ℕ) : (∑ i, ∫ x in V i, |diff g (coordinate q i) h x|^p ∂μ) ≤
      h^p*(∫ x in B, ∑ i, slopePower g (coordinate q i) (h/((n+1:ℕ):ℝ)) p x ∂μ) := by
    rw [integral_finset_sum _]
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      apply longIntegral_le_short μ g hg (coordinate q i) (coordinate_norm_le q i) h p hh hp
        (V i) B (hV i) hB (n+1) (Nat.succ_pos _)
      intro k hk
      apply hsub i
      · positivity
      · have hk' : (k:ℝ) ≤ (n+1:ℕ) := by
          exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hk))
        have hn' : (0:ℝ)<(n+1:ℕ) := by positivity
        have H := mul_le_mul_of_nonneg_right hk' (div_nonneg hh.le hn'.le)
        exact H.trans_eq (by field_simp)
    · intro i hi
      simpa using integrable_slopePower μ g hg (coordinate q i) (coordinate_norm_le q i) _ _
        (div_pos hh (by positivity)) (by linarith : 0≤p) B hB 0
  have hlim := (integratedSlope_tendsto q μ g hg h p hh (by linarith) B hB).const_mul (h^p)
  have hfirst := ge_of_tendsto' hlim hN
  apply hfirst.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∫ _x in B, (1:ℝ) ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun x => Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
      · exact integrable_const _
      · exact ae_of_all _ hgrad
    _ = _ := by simp [Measure.real, Measure.restrict_apply_univ]

theorem continuous_box_conjugate (g : Vec q ι → ℝ) (hg : LipschitzWith 1 g)
    (h p : ℝ) (hh : 0<h) (hpq : p.HolderConjugate q.toReal) (B : Set (Vec q ι))
    (hB : μ B ≠ ∞) (V : ι → Set (Vec q ι)) (hV : ∀ i, μ (V i) ≠ ∞)
    (hsub : ∀ i t, 0≤t → t≤h →
      (fun x : Vec q ι => x+t • coordinate q i) '' V i ⊆ B) :
    (∑ i, ∫ x in V i, |diff g (coordinate q i) h x|^p ∂μ) ≤ h^p*(μ B).toReal :=
  continuous_box_bound q μ g hg h p hh hpq.lt.le B hB V hV hsub (gradient_powered_le q g hg p hpq)

end FarmerJohnson.BoxContinuous

#print axioms FarmerJohnson.BoxContinuous.slopePower_tendsto
#print axioms FarmerJohnson.BoxContinuous.integratedSlope_tendsto
#print axioms FarmerJohnson.BoxContinuous.continuous_box_bound
#print axioms FarmerJohnson.BoxContinuous.continuous_box_conjugate

import APSS_TheoremBGaussianLower

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 150000

/-- A positive absolute constant in a simple Gaussian lower-tail estimate. -/
def gaussianTailLowerConstant : ℝ := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-1)

theorem gaussianTailLowerConstant_pos : 0 < gaussianTailLowerConstant := by
  unfold gaussianTailLowerConstant
  positivity [Real.pi_pos]

/-- A direct lower bound obtained by integrating the Gaussian density
over [t,t+1]. No normal tail asymptotics are needed. -/
theorem gaussian_tail_absolute_lower {t : ℝ} (ht : 0 ≤ t) :
    gaussianTailLowerConstant*Real.exp (-t^2) ≤
      (gaussianReal 0 1).real {x:ℝ | t ≤ |x|} := by
  let c := gaussianTailLowerConstant*Real.exp (-t^2)
  have hc : 0 ≤ c := (mul_pos gaussianTailLowerConstant_pos (Real.exp_pos _)).le
  let S := Set.Icc t (t+1)
  have hSm : MeasurableSet S := measurableSet_Icc
  have hvol : volume S = 1 := by
    dsimp [S]
    rw [Real.volume_Icc,show t+1-t=1 by ring,ENNReal.ofReal_one]
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hvol]; norm_num⟩
  have hdom (x : ℝ) (hx : x ∈ S) : c ≤ gaussianPDFReal 0 1 x := by
    have hx0 : 0 ≤ x := ht.trans hx.1
    have hsq : x^2 ≤ (t+1)^2 := pow_le_pow_left₀ hx0 hx.2 2
    unfold c gaussianTailLowerConstant gaussianPDFReal
    simp only [NNReal.coe_one,mul_one,sub_zero]
    rw [mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity [Real.pi_pos])
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (t-1)]
  have hInt := integral_mono_ae (integrable_const c)
    (integrable_gaussianPDFReal 0 1).restrict (by filter_upwards [ae_restrict_mem hSm] with x hx using hdom x hx)
  have hCint : (∫ _x in S, c) = c := by
    rw [integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,hvol]
    simp
  rw [hCint] at hInt
  have H : c ≤ (gaussianReal 0 1).real S := by
    rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal (hc.trans hInt)]
    exact hInt
  exact H.trans (measureReal_mono (fun x hx=>show t ≤ |x| from hx.1.trans (le_abs_self x)))

theorem gaussianTailLowerConstant_le_one : gaussianTailLowerConstant ≤ 1 := by
  have H := gaussian_tail_absolute_lower (t:=0) le_rfl
  simp at H
  exact H

def gaussianMaxLowerConstant : ℝ := 1-Real.exp (-gaussianTailLowerConstant/2)

theorem gaussianMaxLowerConstant_pos : 0 < gaussianMaxLowerConstant := by
  have H := Real.exp_lt_exp.mpr (show -gaussianTailLowerConstant/2 < 0 by linarith [gaussianTailLowerConstant_pos])
  rw [Real.exp_zero] at H
  unfold gaussianMaxLowerConstant
  linarith

/-- An arbitrary integrable nonnegative envelope dominating k independent
standard Gaussian absolute values has mean at least c sqrt(log(k+1)). -/
theorem gaussian_independent_max_lower {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset ι) (hS : S.Nonempty)
    (g : ι → Ω → ℝ) (hg : ∀ i, Measurable (g i))
    (hind : iIndepFun g μ) (hlaw : ∀ i ∈ S, μ.map (g i) = gaussianReal 0 1)
    (F : Ω → ℝ) (hFi : Integrable F μ) (hF0 : ∀ z, 0 ≤ F z)
    (hdom : ∀ i ∈ S, ∀ z, |g i z| ≤ F z) :
    gaussianMaxLowerConstant*Real.sqrt (Real.log ((S.card:ℝ)+1)) ≤ ∫ z, F z ∂μ := by
  classical
  let k : ℝ := S.card
  let t := Real.sqrt (Real.log (k+1))
  let c := gaussianTailLowerConstant
  have hk : 1 ≤ k := by
    change (1:ℝ) ≤ (S.card:ℝ)
    exact_mod_cast (show 1 ≤ S.card from Finset.card_pos.mpr hS)
  have hk0 : 0 < k := by linarith
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hc : 0 < c := gaussianTailLowerConstant_pos
  have hc1 : c ≤ 1 := gaussianTailLowerConstant_le_one
  have hlog : 0 ≤ Real.log (k+1) := Real.log_nonneg (by linarith)
  have hTail : c/(k+1) ≤ (gaussianReal 0 1).real {x:ℝ | t ≤ |x|} := by
    have H := gaussian_tail_absolute_lower ht
    have he : Real.exp (-t^2) = 1/(k+1) := by
      dsimp [t]
      rw [Real.sq_sqrt hlog,Real.exp_neg,Real.exp_log (by linarith : 0 < k+1),one_div]
    rw [he] at H
    simpa [c,mul_one_div,div_eq_mul_inv] using H
  let B : Set ℝ := {x | |x| < t}
  have hBm : MeasurableSet B := measurableSet_lt (continuous_abs.measurable) measurable_const
  have hBc : Bᶜ = {x : ℝ | t ≤ |x|} := by ext x; simp [B,not_lt]
  have hBelow : (gaussianReal 0 1).real B ≤ 1-c/(k+1) := by
    rw [←hBc,measureReal_compl hBm,probReal_univ] at hTail
    linarith
  let E : Set Ω := (⋂ i ∈ S, g i ⁻¹' B)ᶜ
  have hEm : MeasurableSet E := by
    dsimp [E]
    apply MeasurableSet.compl
    exact MeasurableSet.biInter S.finite_toSet.countable (fun i _=>hg i hBm)
  have hprod : μ.real Eᶜ = ((gaussianReal 0 1).real B)^S.card := by
    dsimp [E]
    rw [compl_compl,measureReal_def,hind.measure_inter_preimage_eq_mul S (fun i _=>hBm),ENNReal.toReal_prod]
    have h (i : ι) (hi : i∈S) : (μ (g i ⁻¹' B)).toReal = (gaussianReal 0 1).real B := by
      rw [←Measure.map_apply (hg i) hBm,hlaw i hi,measureReal_def]
    rw [Finset.prod_congr rfl h,Finset.prod_const]
  have hEbelow : μ.real Eᶜ ≤ Real.exp (-c/2) := by
    rw [hprod]
    calc
      _ ≤ (Real.exp (-(c/(k+1))))^S.card := pow_le_pow_left₀ (by positivity : 0 ≤ (gaussianReal 0 1).real B)
        (hBelow.trans (Real.one_sub_le_exp_neg _)) _
      _ = Real.exp (-(k*c/(k+1))) := by rw [←Real.exp_nat_mul]; congr 1; dsimp [k]; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have H : c/2 ≤ k*c/(k+1) := (le_div_iff₀ (by linarith : 0 < k+1)).mpr (by nlinarith)
        linarith
  rw [measureReal_compl hEm,probReal_univ] at hEbelow
  have hmE : gaussianMaxLowerConstant ≤ μ.real E := by unfold gaussianMaxLowerConstant; linarith
  have hpoint (z : Ω) : E.indicator (fun _ => t) z ≤ F z := by
    by_cases hz : z∈E
    · rw [Set.indicator_of_mem hz]
      have H : ∃ i ∈ S, t ≤ |g i z| := by
        by_contra! h
        apply hz
        simpa [B] using h
      obtain ⟨i,hi,hi'⟩ := H
      exact hi'.trans (hdom i hi z)
    · rw [Set.indicator_of_notMem hz]
      exact hF0 z
  have hIi : Integrable (E.indicator (fun _=>t)) μ := (integrable_const _).indicator hEm
  have H := integral_mono hIi hFi hpoint
  rw [integral_indicator hEm,integral_const,measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  change (μ.real E)*t ≤ _ at H
  exact (mul_le_mul_of_nonneg_right hmE ht).trans H

#print axioms gaussianTailLowerConstant_pos
#print axioms gaussian_tail_absolute_lower
#print axioms gaussianTailLowerConstant_le_one
#print axioms gaussianMaxLowerConstant_pos
#print axioms gaussian_independent_max_lower
end
end APSS

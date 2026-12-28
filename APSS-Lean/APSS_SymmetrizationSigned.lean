module
public import APSS_SymmetrizationJensen
public import APSS_AbsorptionIntegral
public import Mathlib.Analysis.MeanInequalitiesPow
public section
open MeasureTheory
open scoped BigOperators
namespace APSS

/-- After invariance of the law of the independent-copy difference, the
signed supremum is bounded by two independent one-copy suprema. Summing over
the signs (any bijection e models sign reversal) gives exactly the factor
2^r in the power moment. -/
theorem symmetrization_signed_power {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : S ≃ S)
    (F : S → Ω → ℝ) (H : Ω × Ω → ℝ) (P : S → Ω × Ω → ℝ)
    (r : ℝ) (hr : 1 ≤ r)
    (hF0 : ∀ s ω, 0 ≤ F s ω) (hP0 : ∀ s w, 0 ≤ P s w)
    (hFi : ∀ s, Integrable (fun ω => (F s ω)^r) μ)
    (hPi : ∀ s, Integrable (fun w => (P s w)^r) (μ.prod μ))
    (hLaw : ∀ s, (∫ w, (P s w)^r ∂(μ.prod μ)) = ∫ w, (H w)^r ∂(μ.prod μ))
    (hbound : ∀ s w, P s w ≤ F s w.1+F (e s) w.2) :
    (∫ w, (H w)^r ∂(μ.prod μ)) ≤
      (2:ℝ)^r * ((∑ s, ∫ ω, (F s ω)^r ∂μ)/(Fintype.card S : ℝ)) := by
  classical
  let c : ℝ := (2:ℝ)^(r-1)
  let J : S → ℝ := fun s => ∫ ω, (F s ω)^r ∂μ
  let z : ℝ := ∫ w, (H w)^r ∂(μ.prod μ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpoint (s : S) (w : Ω × Ω) : (P s w)^r ≤
      c*((F s w.1)^r+(F (e s) w.2)^r) := by
    refine (Real.rpow_le_rpow (hP0 s w) (hbound s w) (by linarith)).trans ?_
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨F s w.1, hF0 s w.1⟩ : NNReal)
      (⟨F (e s) w.2, hF0 (e s) w.2⟩ : NNReal) hr
  have hs (s : S) : z ≤ c*(J s+J (e s)) := by
    have hf := (hFi s).comp_fst μ
    have hg := (hFi (e s)).comp_snd μ
    have H' := integral_mono (hPi s) ((hf.add hg).const_mul c) (hpoint s)
    change (∫ w, (P s w)^r ∂(μ.prod μ)) ≤
      ∫ w, c*((F s w.1)^r+(F (e s) w.2)^r) ∂(μ.prod μ) at H'
    have hf' := integral_fun_fst (μ := μ) (ν := μ) (fun ω => (F s ω)^r)
    have hg' := integral_fun_snd (μ := μ) (ν := μ) (fun ω => (F (e s) ω)^r)
    rw [hLaw s, integral_const_mul, integral_add hf hg, hf', hg'] at H'
    simpa [z,J] using H'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hs s)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum,
    Finset.sum_add_distrib] at hsum
  have hp : (∑ s, J (e s)) = ∑ s, J s := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hp] at hsum
  have hn : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpow : c*2 = (2:ℝ)^r := by
    dsimp [c]
    rw [← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
    congr 1
    ring
  change z ≤ (2:ℝ)^r*((∑ s, J s)/(Fintype.card S : ℝ))
  rw [← hpow, ← mul_div_assoc, le_div_iff₀ hn]
  nlinarith [hsum]

/-- From the centered-copy and signed-copy power estimates to the norm
estimate used in the absorption argument. -/
theorem symmetrization_norm_from_power {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    (μ : Measure Ω) (F : S → Ω → ℝ) (C R : Ω → ℝ) (r : ℝ) (hr : 0 < r)
    (hC : AEStronglyMeasurable C μ) (hR : AEStronglyMeasurable R μ)
    (hC0 : ∀ ω, 0 ≤ C ω) (hR0 : ∀ ω, 0 ≤ R ω)
    (hFi : ∀ s, Integrable (fun ω => (F s ω)^r) μ)
    (hRpow : ∀ ω, (R ω)^r = (∑ s, (F s ω)^r)/(Fintype.card S : ℝ))
    (hbound : (∫ ω, (C ω)^r ∂μ) ≤
      (2:ℝ)^r*((∑ s, ∫ ω, (F s ω)^r ∂μ)/(Fintype.card S : ℝ))) :
    lpNorm C (ENNReal.ofReal r) μ ≤ 2*lpNorm R (ENNReal.ofReal r) μ := by
  classical
  have he : (∫ ω, (R ω)^r ∂μ) = (∑ s, ∫ ω, (F s ω)^r ∂μ)/(Fintype.card S : ℝ) := by
    simp_rw [hRpow]
    rw [integral_div,integral_finsetSum _ (fun s _ => hFi s)]
  rw [← he] at hbound
  rw [lpNorm_nonneg_power_integral μ C r hr hC hC0,
    lpNorm_nonneg_power_integral μ R r hr hR hR0]
  have H := Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hC0 ω) _)
    hbound (by positivity : 0 ≤ 1/r)
  refine H.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (integral_nonneg fun ω => Real.rpow_nonneg (hR0 ω) _),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), mul_one_div_cancel hr.ne', Real.rpow_one]

#print axioms symmetrization_signed_power
#print axioms symmetrization_norm_from_power
end APSS

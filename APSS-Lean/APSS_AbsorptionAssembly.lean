module
public import APSS_AbsorptionIntegral
public section
open MeasureTheory
open scoped ENNReal
namespace APSS

theorem memLp_of_nonneg_power_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (p : ℝ) (hp : 0 < p)
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    (hi : Integrable (fun ω => (f ω)^p) μ) :
    MemLp f (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (by simp [hp]) ENNReal.ofReal_ne_top).1
  have he : (fun ω => ‖f ω‖ ^ (ENNReal.ofReal p).toReal) = (fun ω => (f ω)^p) := by
    funext ω
    rw [Real.norm_of_nonneg (hf0 ω),ENNReal.toReal_ofReal hp.le]
  rw [he]
  exact hi

theorem absorption_product_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M D : Ω → ℝ) (h q : ℝ) (hh : 0 < h) (hq : 1 < q)
    (hM : Measurable M) (hD : Measurable D)
    (hM0 : ∀ ω, 0 ≤ M ω) (hD0 : ∀ ω, 0 ≤ D ω)
    (hMi : Integrable (fun ω => (M ω)^(h*q)) μ)
    (hDi : Integrable (fun ω => (D ω)^(h*q)) μ) :
    MemLp (fun ω => (M ω)^(q-1)*D ω) (ENNReal.ofReal h) μ := by
  let s := q/(q-1)
  have hq0 : 0 < q := by linarith
  have hs : q.HolderConjugate s := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
  let F : Ω → ℝ := fun ω => (M ω)^(h*(q-1))
  let G : Ω → ℝ := fun ω => (D ω)^h
  have hF0 (ω : Ω) : 0 ≤ F ω := Real.rpow_nonneg (hM0 ω) _
  have hG0 (ω : Ω) : 0 ≤ G ω := Real.rpow_nonneg (hD0 ω) _
  have hFe (ω : Ω) : (F ω)^s = (M ω)^(h*q) := by
    dsimp [F,s]
    rw [← Real.rpow_mul (hM0 ω)]
    congr 1
    field_simp [show q-1 ≠ 0 by linarith]
  have hGe (ω : Ω) : (G ω)^q = (D ω)^(h*q) := by
    dsimp [G]
    rw [← Real.rpow_mul (hD0 ω)]
  have hF : MemLp F (ENNReal.ofReal s) μ :=
    memLp_of_nonneg_power_integrable μ F s hs.symm.pos (hM.pow measurable_const)
      hF0 (by simp_rw [hFe]; exact hMi)
  have hG : MemLp G (ENNReal.ofReal q) μ :=
    memLp_of_nonneg_power_integrable μ G q hq0 (hD.pow measurable_const)
      hG0 (by simp_rw [hGe]; exact hDi)
  letI : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal q) := hs.symm.ennrealOfReal
  have hi := hF.integrable_mul hG
  apply memLp_of_nonneg_power_integrable μ _ h hh
    (show Measurable (fun ω => (M ω)^(q-1)*D ω) from (hM.pow measurable_const).mul hD)
    (fun ω => mul_nonneg (Real.rpow_nonneg (hM0 ω) _) (hD0 ω))
  have he : (fun ω => ((M ω)^(q-1)*D ω)^h) = F*G := by
    funext ω
    change ((M ω)^(q-1)*D ω)^h = F ω*G ω
    dsimp [F,G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hM0 ω) _) (hD0 ω),
      ← Real.rpow_mul (hM0 ω),mul_comm (q-1) h]
  rw [he]
  exact hi

/-- Assembly of deterministic clipping and the symmetrized moment bound.
All analytic dependence on the concrete matrices is isolated in hclip and hsym. -/
theorem absorption_from_symmetrized {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M D R : Ω → ℝ) (h q A C : ℝ)
    (hh : 1 ≤ h) (hq : 1 < q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : Measurable M) (hD : Measurable D)
    (hM0 : ∀ ω, 0 ≤ M ω) (hD0 : ∀ ω, 0 ≤ D ω)
    (hR0 : ∀ ω, 0 ≤ R ω)
    (hMi : Integrable (fun ω => (M ω)^(h*q)) μ)
    (hDi : Integrable (fun ω => (D ω)^(h*q)) μ)
    (hclip : ∀ ω, R ω ≤ (1/4)* (M ω)^q + C*(M ω)^(q-1)*D ω)
    (hsym : (lpNorm M (ENNReal.ofReal (h*q)) μ)^q ≤
      A^q + 2*lpNorm R (ENNReal.ofReal h) μ) :
    lpNorm M (ENNReal.ofReal (h*q)) μ ≤
      2^(1/q)*A + 4*C*lpNorm D (ENNReal.ofReal (h*q)) μ := by
  have hh0 : 0 < h := by linarith
  have hq0 : 0 < q := by linarith
  let p := ENNReal.ofReal h
  let F : Ω → ℝ := fun ω => (M ω)^q
  let G : Ω → ℝ := fun ω => (M ω)^(q-1)*D ω
  have hF : MemLp F p μ := by
    apply memLp_of_nonneg_power_integrable μ F h hh0 (hM.pow measurable_const)
      (fun ω => Real.rpow_nonneg (hM0 ω) _)
    have he (ω : Ω) : (F ω)^h = (M ω)^(h*q) := by
      dsimp [F]
      rw [← Real.rpow_mul (hM0 ω),mul_comm q h]
    simp_rw [he]
    exact hMi
  have hG : MemLp G p μ := absorption_product_memLp μ M D h q hh0 hq hM hD hM0 hD0 hMi hDi
  have hp : 1 ≤ p := by
    simpa [p] using ENNReal.ofReal_le_ofReal hh
  let a : ℝ := 1/4
  have h₁ : lpNorm R p μ ≤ lpNorm (a • F + C • G) p μ := by
    apply lpNorm_mono_real ((hF.const_smul a).add (hG.const_smul C))
    intro ω
    rw [Real.norm_of_nonneg (hR0 ω)]
    change R ω ≤ a*(M ω)^q+C*((M ω)^(q-1)*D ω)
    simpa only [a, mul_assoc] using hclip ω
  have h₂ := lpNorm_add_le (hF.const_smul a) (g := C • G) hp
  rw [lpNorm_const_smul,lpNorm_const_smul] at h₂
  have h₂' : lpNorm (a • F + C • G) p μ ≤ a*lpNorm F p μ+C*lpNorm G p μ := by
    simpa [Real.norm_of_nonneg hC, Real.norm_of_nonneg (by norm_num [a] : 0 ≤ a)] using h₂
  have h₃ := lpNorm_power_scale μ M h q hh0 hq0 hM hM0
  have h₄ := absorption_holder_norm μ M D h q hh0 hq hM hD hM0 hD0 hMi hDi
  let U := lpNorm M (ENNReal.ofReal (h*q)) μ
  let W := lpNorm D (ENNReal.ofReal (h*q)) μ
  have hR : lpNorm R p μ ≤ (1/4)*U^q+C*U^(q-1)*W := by
    refine (h₁.trans h₂').trans ?_
    change a*lpNorm (fun ω => (M ω)^q) (ENNReal.ofReal h) μ+C*lpNorm (fun ω => (M ω)^(q-1)*D ω) (ENNReal.ofReal h) μ ≤ _
    rw [h₃]
    exact add_le_add le_rfl (by simpa only [mul_assoc, U, W] using mul_le_mul_of_nonneg_left h₄ hC)
  change U^q ≤ A^q+2*lpNorm R p μ at hsym
  have hU : 0 ≤ U := lpNorm_nonneg
  have hW : 0 ≤ W := lpNorm_nonneg
  have hbound : U^q ≤ A^q+(1/2)*U^q+(2*C)*U^(q-1)*W := by linarith
  have H := scalar_absorption U A (2*C) W q hq.le hU hA (by positivity) hW hbound
  change U ≤ 2^(1/q)*A+4*C*W
  linarith

#print axioms memLp_of_nonneg_power_integrable
#print axioms absorption_product_memLp
#print axioms absorption_from_symmetrized
end APSS

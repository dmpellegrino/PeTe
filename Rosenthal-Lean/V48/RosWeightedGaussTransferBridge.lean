import RosWeightedGaussTransferIntegral
open Finset MeasureTheory
namespace RosWeighted
noncomputable section

theorem radial_transfer_parameters (p H K δ : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ R > 0, (2*H^p/R^2)*(1+K) ≤ δ/4 := by
  let U := 8*(H^p+1)*(K+1)/δ
  have hU : 0 < U := by dsimp [U]; positivity
  let R := Real.sqrt U+1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,?_⟩
  have hR2 : U ≤ R^2 := by
    dsimp [R]
    nlinarith [Real.sq_sqrt hU.le, Real.sqrt_nonneg U]
  have hmul := mul_le_mul_of_nonneg_left hR2 hδ.le
  have hUeq : δ*U = 8*(H^p+1)*(K+1) := by dsimp [U]; field_simp
  rw [hUeq] at hmul
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
  have hterm := mul_le_mul_of_nonneg_right (show H^p ≤ H^p+1 by linarith) (show 0 ≤ K+1 by linarith)
  calc
    2*H^p*(1+K) = 2*(H^p*(K+1)) := by ring
    _ ≤ 2*((H^p+1)*(K+1)) := mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ = (8*(H^p+1)*(K+1))/4 := by ring
    _ ≤ δ*R^2/4 := div_le_div_of_nonneg_right hmul (by norm_num)
    _ = _ := by ring

theorem radial_expectation_bridge {E A : Type} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [Fintype A] [Nonempty A]
    (μ : Measure E) [IsProbabilityMeasure μ] (Z : A → E)
    (p H R ε η K : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (hR : 0 < R) (hε : 0 ≤ ε)
    (g : E → ℂ) (hg : Continuous g) (hBound : ∀ z, ‖g z‖ ≤ H^p+ε)
    (hLocal : ∀ z, ‖z‖ ≤ R → ‖g z-(truncatedNormPower p H z:ℂ)‖ ≤ ε)
    (hZ : finiteMean (fun x => ‖Z x‖^2) ≤ 1)
    (hsq : Integrable (fun z : E => ‖z‖^2) μ)
    (hK : (∫ z, ‖z‖^2 ∂μ) ≤ K)
    (hTest : ‖complexFiniteMean (fun x => g (Z x))-(∫ z, g z ∂μ)‖ ≤ η) :
    |finiteMean (fun x => truncatedNormPower p H (Z x))-(∫ z, truncatedNormPower p H z ∂μ)| ≤
      2*ε+η+(2*H^p/R^2)*(1+K) := by
  have h1 := finite_radial_error p H R ε hp hH hR hε g hBound hLocal Z 1 hZ
  have h2 := integral_radial_error μ p H R ε hp hH hR hε g hg hBound hLocal K hsq hK
  let a : ℂ := (finiteMean (fun x => truncatedNormPower p H (Z x)):ℝ)
  let b := complexFiniteMean (fun x => g (Z x))
  let c := ∫ z, g z ∂μ
  let d : ℂ := ((∫ z, truncatedNormPower p H z ∂μ):ℝ)
  have he : a-d = -(b-a)+(b-c)+(c-d) := by ring
  have h : ‖a-d‖ ≤ ‖b-a‖+‖b-c‖+‖c-d‖ := by
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [← norm_neg (b-a)]
    exact add_le_add_right (norm_add_le _ _) _
  have hh := h.trans (add_le_add (add_le_add h1 hTest) h2)
  dsimp [a,b,c,d] at hh
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  calc
    _ ≤ _ := hh
    _ = _ := by ring

#print axioms radial_expectation_bridge
#print axioms radial_transfer_parameters
end
end RosWeighted

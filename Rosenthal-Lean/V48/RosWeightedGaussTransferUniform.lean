import RosWeightedGaussTransferBridge
open Finset MeasureTheory
namespace RosWeighted
noncomputable section

theorem real_truncated_uniform_measure (p H δ K : ℝ) (hp : 2 < p) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hK : 0 ≤ K) (μ : ℝ → Measure ℝ)
    [∀ V, IsProbabilityMeasure (μ V)]
    (hSq : ∀ V, 0 ≤ V → V ≤ 1 → Integrable (fun z : ℝ => ‖z‖^2) (μ V))
    (hVar : ∀ V, 0 ≤ V → V ≤ 1 → (∫ z, ‖z‖^2 ∂μ V) ≤ K)
    (hChar : ∀ V t, 0 ≤ V → V ≤ 1 →
      (∫ z, Complex.exp (((t*z:ℝ):ℂ)*Complex.I) ∂μ V) = (Real.exp (-t^2*V/2):ℂ)) :
    ∃ c > 0, ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
      [Nonempty X] (v : I → X → ℝ) (s : X) (V P : ℝ),
      V = (∑ i, finiteMean (fun x => (v i x)^2)) →
      P = (∑ i, finiteMean (fun x => |v i x|^p)) → V ≤ 1 → P ≤ c →
      |finiteMean (fun ω : RealPhaseSpace I X => truncatedNormPower p H (realPhaseRow v ω s)) -
        (∫ z, truncatedNormPower p H z ∂μ V)| ≤ δ := by
  obtain ⟨R,hR,hCost⟩ := radial_transfer_parameters p H K δ hH hK hδ
  obtain ⟨S,b,hBound,hLocal⟩ := real_radial_fourier_approx p H R (δ/8) hp.le hH hR.le (by linarith)
  obtain ⟨c,hc,hApprox⟩ := real_finite_fourier_uniform p (δ/4) hp (by linarith) S b
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun _ _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hRow : finiteMean (fun ω : RealPhaseSpace I X => ‖realPhaseRow v ω s‖^2) ≤ 1 := by
    unfold finiteMean
    rw [real_row_variance]
    simp_rw [Real.norm_eq_abs,sq_abs]
    change (∑ i, finiteMean (fun x => (v i x)^2)) ≤ 1
    rwa [← hV]
  let g : ℝ → ℂ := fun z => ∑ t ∈ S, b t*Complex.exp (((t*z:ℝ):ℂ)*Complex.I)
  have hg : Continuous g := continuous_fourier_sum (fun t z : ℝ => t*z) (fun t => continuous_const.mul continuous_id) S b
  have hTest : ‖complexFiniteMean (fun ω : RealPhaseSpace I X => g (realPhaseRow v ω s))-(∫ z,g z ∂μ V)‖ ≤ δ/4 := by
    dsimp only [g]
    rw [complexFiniteMean_fourier S b,integral_fourier_sum (μ V) (fun t z : ℝ => t*z)
      (fun _ => continuous_const.mul continuous_id) S b]
    simp_rw [hChar V _ hV0 hV1]
    exact hApprox v s V P hV hP hV1 hPc
  have h := radial_expectation_bridge (μ V) (fun ω : RealPhaseSpace I X => realPhaseRow v ω s)
    p H R (δ/8) (δ/4) K (by linarith) hH hR (by linarith) g hg hBound
    (fun z hz => hLocal z (by simpa [Real.norm_eq_abs] using hz)) hRow (hSq V hV0 hV1) (hVar V hV0 hV1) hTest
  exact h.trans (by linarith)

theorem complex_truncated_uniform_measure (p H δ K : ℝ) (hp : 2 < p) (hH : 0 ≤ H)
    (hδ : 0 < δ) (hK : 0 ≤ K) (μ : ℝ → Measure ℂ)
    [∀ V, IsProbabilityMeasure (μ V)]
    (hSq : ∀ V, 0 ≤ V → V ≤ 1 → Integrable (fun z : ℂ => ‖z‖^2) (μ V))
    (hVar : ∀ V, 0 ≤ V → V ≤ 1 → (∫ z, ‖z‖^2 ∂μ V) ≤ K)
    (hChar : ∀ V (t : ℂ), 0 ≤ V → V ≤ 1 →
      (∫ z, Complex.exp (((t*z).re:ℂ)*Complex.I) ∂μ V) = (Real.exp (-‖t‖^2*V/4):ℂ)) :
    ∃ c > 0, ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
      [Nonempty X] (v : I → X → ℂ) (s : X) (V P : ℝ),
      V = (∑ i, finiteMean (fun x => ‖v i x‖^2)) →
      P = (∑ i, finiteMean (fun x => ‖v i x‖^p)) → V ≤ 1 → P ≤ c →
      |finiteMean (fun ω : PhaseSpace I X => truncatedNormPower p H (phaseRow v ω s)) -
        (∫ z, truncatedNormPower p H z ∂μ V)| ≤ δ := by
  obtain ⟨R,hR,hCost⟩ := radial_transfer_parameters p H K δ hH hK hδ
  obtain ⟨S,b,hBound,hLocal⟩ := complex_radial_fourier_approx p H R (δ/8) hp.le hH hR.le (by linarith)
  obtain ⟨c,hc,hApprox⟩ := complex_finite_fourier_uniform p (δ/4) hp (by linarith) S b
  refine ⟨c,hc,?_⟩
  intro I X _ _ _ _ _ v s V P hV hP hV1 hPc
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun _ _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hRow : finiteMean (fun ω : PhaseSpace I X => ‖phaseRow v ω s‖^2) ≤ 1 := by
    unfold finiteMean
    rw [phase_row_variance]
    change (∑ i, finiteMean (fun x => ‖v i x‖^2)) ≤ 1
    rw [← hV]
    exact hV1
  let g : ℂ → ℂ := fun z => ∑ t ∈ S, b t*Complex.exp (((t*z).re:ℂ)*Complex.I)
  have hg : Continuous g := continuous_fourier_sum (fun t z : ℂ => (t*z).re)
    (fun _ => Complex.continuous_re.comp (continuous_const.mul continuous_id)) S b
  have hTest : ‖complexFiniteMean (fun ω : PhaseSpace I X => g (phaseRow v ω s))-(∫ z,g z ∂μ V)‖ ≤ δ/4 := by
    dsimp only [g]
    rw [complexFiniteMean_fourier S b,integral_fourier_sum (μ V) (fun t z : ℂ => (t*z).re)
      (fun _ => Complex.continuous_re.comp (continuous_const.mul continuous_id)) S b]
    simp_rw [hChar V _ hV0 hV1]
    exact hApprox v s V P hV hP hV1 hPc
  have h := radial_expectation_bridge (μ V) (fun ω : PhaseSpace I X => phaseRow v ω s)
    p H R (δ/8) (δ/4) K (by linarith) hH hR (by linarith) g hg hBound hLocal hRow
    (hSq V hV0 hV1) (hVar V hV0 hV1) hTest
  exact h.trans (by linarith)

#print axioms real_truncated_uniform_measure
#print axioms complex_truncated_uniform_measure
end
end RosWeighted

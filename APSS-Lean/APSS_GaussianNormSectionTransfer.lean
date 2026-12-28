import APSS_SectionGaussianNecessity
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem gaussianNorm_quantile_mean {d : ℕ} (hd : 0 < d)
    (f : GSpace d → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ M : ℝ, 0 < M →
      (∫ z, f z ∂stdGaussianE d) ≤ M →
      ∃ h : 0 ≤ M/gaussianMomentFactor 1,
        LipschitzWith ⟨M/gaussianMomentFactor 1,h⟩ f)
    (hprob : Real.exp (-(gaussianMomentFactor 1)^2/8) <
      (stdGaussianE d {z | f z ≤ K}).toReal) :
    (∫ z, f z ∂stdGaussianE d) ≤ 2*K := by
  let μ := stdGaussianE d
  let M := ∫ z, f z ∂μ
  change M ≤ 2*K
  by_contra! hbad
  have hM : 0 < M := by linarith
  obtain ⟨hσ0,hl⟩ := hlip M hM le_rfl
  let σ : ℝ≥0 := ⟨M/gaussianMomentFactor 1,hσ0⟩
  have hσ : 0 < σ := by
    change 0 < M/gaussianMomentFactor 1
    exact div_pos hM sectionGaussian_absMean_pos
  have H := GaussianLipConcen.gaussian_lipschitz_concentration_one_sided hd hσ hl.neg
    (M/2) (by positivity)
  change (μ {z | M/2 ≤ -f z - ∫ v, -f v ∂μ}).toReal ≤
      Real.exp (-(M/2)^2/(2*(σ:ℝ)^2)) at H
  rw [integral_neg] at H
  have hsub : {z | f z ≤ K} ⊆ {z | M/2 ≤ -f z - -M} := by
    intro z hz
    change f z ≤ K at hz
    change M/2 ≤ -f z - -M
    linarith
  have hp' : (μ {z | f z ≤ K}).toReal ≤ (μ {z | M/2 ≤ -f z - -M}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have E : -(M/2)^2/(2*(σ:ℝ)^2) = -(gaussianMomentFactor 1)^2/8 := by
    change -(M/2)^2/(2*(M/gaussianMomentFactor 1)^2) = _
    field_simp
    <;> ring
  rw [E] at H
  exact (not_lt_of_ge (hp'.trans H)) hprob

theorem gaussianNorm_section_integral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {d : ℕ} (F : Ω → GSpace d) (f : GSpace d → ℝ)
    (hF : Measurable F) (hLaw : μ.map F = stdGaussianE d)
    (hf : Measurable f) (hi : Integrable f (stdGaussianE d)) (h0 : ∀ z, 0 ≤ f z) :
    (∫⁻ ω, ENNReal.ofReal (f (F ω)) ∂μ) =
        ENNReal.ofReal (∫ z, f z ∂stdGaussianE d) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0),← hLaw,
    lintegral_map hf.ennreal_ofReal hF]

theorem gaussianNorm_section_mean_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ → ℕ)
    (F : ∀ N, Ω → GSpace (d N)) (f : ∀ N, GSpace (d N) → ℝ)
    (hF : ∀ N, Measurable (F N)) (hLaw : ∀ N, μ.map (F N) = stdGaussianE (d N))
    (hf : ∀ N, Measurable (f N)) (hi : ∀ N, Integrable (f N) (stdGaussianE (d N)))
    (h0 : ∀ N z, 0 ≤ f N z)
    (hmono : ∀ N K, N ≤ K → ∀ ω, f N (F N ω) ≤ f K (F K ω))
    (hzero : ∀ N, d N = 0 → (∫ z, f N z ∂stdGaussianE (d N)) ≤ 0)
    (hlip : ∀ N (M : ℝ), 0 < M →
      (∫ z, f N z ∂stdGaussianE (d N)) ≤ M →
      ∃ h : 0 ≤ M/gaussianMomentFactor 1,
        LipschitzWith ⟨M/gaussianMomentFactor 1,h⟩ (f N)) :
    (∀ᵐ ω ∂μ, (⨆ N, ENNReal.ofReal (f N (F N ω))) < ⊤) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, (∫ z, f N z ∂stdGaussianE (d N)) ≤ C := by
  let Z := fun ω => ⨆ N, ENNReal.ofReal (f N (F N ω))
  have hZ : Measurable Z := Measurable.iSup (fun N => ((hf N).comp (hF N)).ennreal_ofReal)
  constructor
  · intro hfin
    let c := Real.exp (-(gaussianMomentFactor 1)^2/8)
    have hc : 0 < c := Real.exp_pos _
    have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sectionGaussian_absMean_pos])
    obtain ⟨K,hK⟩ := sectionGaussian_finite_quantile μ Z hZ hfin hc.le hc1
    refine ⟨2*(K:ℝ),by positivity,?_⟩
    intro N
    by_cases hN : d N = 0
    · exact (hzero N hN).trans (by positivity)
    let Q : Set (GSpace (d N)) := {z | f N z ≤ (K:ℝ)}
    have hQ : MeasurableSet Q := measurableSet_le (hf N) measurable_const
    have hs : {ω | Z ω ≤ ENNReal.ofReal (K:ℝ)} ⊆ F N ⁻¹' Q := by
      intro ω hω
      change f N (F N ω) ≤ (K:ℝ)
      exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg K)).mp
        ((le_iSup (fun n => ENNReal.ofReal (f n (F n ω))) N).trans hω)
    have Hmap : μ (F N ⁻¹' Q) = stdGaussianE (d N) Q :=
      (Measure.map_apply (hF N) hQ).symm.trans
        (congrArg (fun ν : Measure (GSpace (d N)) => ν Q) (hLaw N))
    have H : ENNReal.ofReal c < stdGaussianE (d N) Q :=
      (hK.trans_le (measure_mono hs)).trans_eq Hmap
    exact gaussianNorm_quantile_mean (Nat.pos_of_ne_zero hN) (f N)
      (Nat.cast_nonneg K) (hlip N)
      ((ENNReal.ofReal_lt_iff_lt_toReal hc.le (measure_ne_top _ _)).mp H)
  · rintro ⟨C,hC,hbound⟩
    have ht : (∫⁻ ω, Z ω ∂μ) ≤ ENNReal.ofReal C := by
      unfold Z
      rw [lintegral_iSup (μ := μ) (f := fun N ω => ENNReal.ofReal (f N (F N ω))) (fun N => ((hf N).comp (hF N)).ennreal_ofReal)
        (fun N K hNK ω => ENNReal.ofReal_le_ofReal (hmono N K hNK ω))]
      exact iSup_le fun N => (gaussianNorm_section_integral μ (F N) (f N) (hF N)
        (hLaw N) (hf N) (hi N) (h0 N)).le.trans (ENNReal.ofReal_le_ofReal (hbound N))
    exact ae_lt_top' hZ.aemeasurable (ht.trans_lt ENNReal.ofReal_lt_top).ne

#print axioms gaussianNorm_quantile_mean
#print axioms gaussianNorm_section_integral
#print axioms gaussianNorm_section_mean_iff
end
end APSS

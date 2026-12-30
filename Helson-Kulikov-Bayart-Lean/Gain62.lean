import Integrated61
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
variable {n : ℕ} {p κ : ℝ}

theorem gain_raw62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) (x : Fin n → ℂ) :
    sectionGain61 p κ P S x = orbitGain p (polynomialDensity κ (maskPoly61 S x P)) := by
  let Q := maskPoly61 S x P
  let Z := marg61 p (polynomialDensity κ P) S x
  let f := polynomialDensity κ Q
  have hZ : (∫ y, f y ∂bergmanLaw n p) = Z := sliceMass61 p κ P S x
  have hf := polynomial_nonneg κ Q
  change Z * orbitGain p (polynomialDensity κ (normPoly61 κ Z Q)) = orbitGain p f
  rw [← (orbit_entropy hp (polynomial_cont hk Q) hf).2]
  rcases (show 0 ≤ Z from hZ ▸ integral_nonneg hf).eq_or_lt with hz|hz
  · have he := (integral_eq_zero_iff_of_nonneg hf (joint_cont_integrable hp
      (polynomial_cont hk Q))).mp (hZ.trans hz.symm)
    rw [← hz,zero_mul]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    change f y * _ = _
    change f y = 0 at hy
    rw [hy,zero_mul]; rfl
  let g := polynomialDensity κ (normPoly61 κ Z Q)
  have h (y) : g y = f y / Z := normPoly61_density hk hz Q y
  have e (y) : orbitMean g y = orbitMean f y / Z := by
    unfold orbitMean
    simp_rw [h]
    rw [integral_div,div_right_comm]
  rw [← (orbit_entropy hp (polynomial_cont hk (normPoly61 κ Z Q))
    (polynomial_nonneg κ _)).2,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change Z * (g y * log (g y / orbitMean g y)) = f y * log (f y / orbitMean f y)
  rw [e,h,div_div_div_cancel_right₀ hz.ne',← mul_assoc,mul_div_cancel₀ _ hz.ne']

theorem raw_cont62 (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :
    Continuous (fun u : (Fin n → ℂ) × (Fin n → ℂ) =>
      polynomialDensity κ (maskPoly61 S u.1 P) u.2) := by
  simp_rw [polynomialDensity,mask_eval61]
  exact (polynomial_cont hk P).comp (mask61_cont S)

set_option maxHeartbeats 800000 in
theorem raw_orbit_cont62 (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :
    Continuous (fun u : (Fin n → ℂ) × (Fin n → ℂ) =>
      orbitMean (polynomialDensity κ (maskPoly61 S u.1 P)) u.2) := by
  let F := fun u : (Fin n → ℂ) × (Fin n → ℂ) => fun t : ℝ =>
    polynomialDensity κ (maskPoly61 S u.1 P) (orbit t u.2)
  have h1 : Continuous (fun u : ((Fin n → ℂ) × (Fin n → ℂ)) × ℝ => u.1.1) :=
    continuous_fst.fst
  have h2 : Continuous (fun u : ((Fin n → ℂ) × (Fin n → ℂ)) × ℝ => orbit u.2 u.1.2) := by
    apply continuous_pi
    intro i
    simp only [orbit,spin]
    fun_prop
  have hc : Continuous F.uncurry := by
    have h3 := (raw_cont62 hk P S).comp (h1.prodMk h2)
    simpa only [Function.comp_def,Function.uncurry,F] using h3
  have h := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := F) hc (-π) π).div_const (2*π)
  simp only [orbitMean,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π)] at h ⊢
  exact h

theorem product_ent62 (hp : 1 < p) {F : (Fin n → ℂ) × (Fin n → ℂ) → ℝ}
    (cf : Continuous F) (hf : ∀ u, 0 ≤ F u) :
    Integrable (fun u => ent (F u) (∏ j, diskV p (u.2 j)))
      ((bergmanLaw n p).prod (bergmanLaw n p)) := by
  letI := bergman_law_probability n hp
  have hb : ∀ᵐ y ∂bergmanLaw n p, y ∈ Metric.closedBall (0 : Fin n → ℂ) 1 := by
    filter_upwards [interior_ae n hp] with y hy
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (hy j).le
  apply ent_integrable cf.measurable hf
  · obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Fin n → ℂ) 1).prod
      (isCompact_closedBall (0 : Fin n → ℂ) 1)).bddAbove_image cf.continuousOn
    refine ⟨C,?_⟩
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
      Measure.quasiMeasurePreserving_snd.ae hb] with u h1 h2
    exact hC ⟨u,⟨h1,h2⟩,rfl⟩
  · have h := (integrable_const (μ := bergmanLaw n p) (1:ℝ)).mul_prod
      (product_log_integrable n hp (disk_log_integrable hp))
    simpa only [one_mul] using h
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (interior_ae n hp)] with u hu
    exact Finset.prod_pos (fun j _ => diskV_pos p (hu j))

theorem gain_integrable62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) : Integrable (sectionGain61 p κ P S) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  have hi := (product_ent62 hp (raw_cont62 hk P S)
    (fun u => polynomial_nonneg κ _ _)).integral_prod_left
  have hj := (product_ent62 hp (raw_orbit_cont62 hk P S)
    (fun u => orbit_nonneg (polynomial_nonneg κ _) _)).integral_prod_left
  apply (hi.sub hj).congr
  filter_upwards with x
  rw [gain_raw62 hp hk]
  simp only [orbitGain,jointDeficit,deficit,Pi.sub_apply]
  ring

#print axioms gain_raw62
#print axioms gain_integrable62
end Helson

import LogMultiplier
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Set Real
variable {n : ℕ} {p κ : ℝ}

theorem log_split {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi a)) :
    (∫ s in Ioi a, f s) = (∫ s in Ioc a b, f s) + ∫ s in Ioi b, f s := by
  have hd : Disjoint (Ioc a b) (Ioi b) := disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  rw [← Ioc_union_Ioi_eq_Ioi hab,setIntegral_union hd measurableSet_Ioi
    (hi.mono_set (fun _ h => h.1)) (hi.mono_set (Ioi_subset_Ioi hab))]

theorem poisson_unit (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {s : ℝ} (hs : 0 < s) : ‖poissonPair p κ P s‖ ≤ 1 := by
  letI := bergman_law_probability n hp
  have he : ‖poissonPair p κ P s‖^2 ≤ 1 := (poisson_pair_bound hp hk hu P hn hs).trans
    (overlap_le_one (bergman_exchange hp hs) (polynomialDensity κ P ∘ Prod.fst)
      (fun x => polynomial_nonneg κ P x.1) ((paired_integral _ hs _).trans hn))
  nlinarith

theorem log_majorant {s : ℝ} (hs : 0 < s) (P : MvPolynomial (Fin n) ℂ)
    (hb : ‖poissonPair p κ P s‖ ≤ 1) :
    logIntegrand p κ P s ≤ 2*exp (-s)/s ∧
    logIntegrand p κ P s ≤ 1/s + radialPair p κ P s/s := by
  let z := poissonPair p κ P s
  have h1 : 0 ≤ 1-z.re := sub_nonneg.mpr ((Complex.re_le_norm z).trans hb)
  have h2 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
  have he : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold logIntegrand
  constructor
  · apply div_le_div_of_nonneg_right _ hs.le
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (show 1-z.re ≤ 2 by linarith) (exp_pos _).le
  rw [← add_div,← poissonPair_norm p κ P hs]
  apply div_le_div_of_nonneg_right _ hs.le
  exact (mul_le_of_le_one_left h1 he).trans (by linarith)

theorem log_tail (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {R : ℝ} (hr : 1 ≤ R) :
    (∫ s in Ioi (1/cutoff R), logIntegrand p κ P s) ≤
      log (cutoff R) + (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) + 2*exp (-1) := by
  have hcut : 1 ≤ cutoff R :=
    one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hr)))
  have hc := zero_lt_one.trans_le hcut
  have ha := one_div_pos.mpr hc
  have hb := div_le_self zero_le_one hcut
  have hi := (log_representation hp hk P hn).1
  have hmid : IntegrableOn (fun s => radialPair p κ P s/s) (Ioc (1/cutoff R) 1) := by
    have h := correlation_domain hp hr (polynomialDensity κ P) (polynomial_nonneg κ P) hn
      (radialPair p κ P) (radialPair_meas hp κ P) (fun s hs =>
        radial_pair_sq hp hk hu P hn hs.1 (radial_comparison hp hs.1 hk P))
    have he (s) : |radialPair p κ P s| = radialPair p κ P s := abs_of_nonneg (norm_nonneg _)
    simp_rw [he] at h
    exact h.1
  have hj : IntegrableOn (fun s : ℝ => 1/s) (Ioc (1/cutoff R) 1) :=
    ((continuousOn_const.div continuousOn_id (fun s hs => (ha.trans_le hs.1).ne') :
      ContinuousOn (fun s : ℝ => 1/s) (Icc (1/cutoff R) 1)).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [log_split hb (hi.mono_set (Ioi_subset_Ioi ha.le)),poisson_interval p κ P hr]
  apply add_le_add
  · have hlog : (∫ s in Ioc (1/cutoff R) 1, 1/s) = log (cutoff R) := by
      rw [← intervalIntegral.integral_of_le hb,integral_one_div,one_div_one_div]
      rw [uIcc_of_le hb]
      exact fun h => (not_lt.mpr h.1) ha
    rw [← hlog,intervalIntegral.integral_of_le hb,← integral_add hj hmid]
    apply setIntegral_mono_on (hi.mono_set fun _ h => ha.trans h.1) (hj.add hmid) measurableSet_Ioc
    intro s hs
    have h := ha.trans hs.1
    exact (log_majorant h P (poisson_unit hp hk hu P hn h)).2
  rw [← integral_exp_neg_Ioi 1,← integral_const_mul]
  apply setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi zero_le_one))
    ((integrableOn_exp_neg_Ioi 1).const_mul 2) measurableSet_Ioi
  intro s hs
  have h : 0 < s := zero_lt_one.trans hs
  exact (log_majorant h P (poisson_unit hp hk hu P hn h)).1.trans
    (div_le_self (by positivity) (le_of_lt hs))

#print axioms log_tail
end Helson

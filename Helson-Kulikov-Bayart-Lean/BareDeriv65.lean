import Bare65
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Filter Topology Set
variable {n : ℕ} {p κ r b : ℝ}

def bareIntegrand65 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :=
  (ent (polynomialDensity κ P y) (∏ j, diskV p (y j)) +
    polynomialDensity κ P y*(n*(p/(p-1))))/p

theorem bareInt65 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    Integrable (bareIntegrand65 p κ P) (bergmanLaw n p) ∧
    (∫ y, bareIntegrand65 p κ P y ∂bergmanLaw n p) =
      bareSlope65 p κ P (∫ y, polynomialDensity κ P y ∂bergmanLaw n p) := by
  have he := joint_ent_integrable hp (polynomial_cont hk P) (polynomial_nonneg κ P)
  have hq := joint_cont_integrable hp (polynomial_cont hk P)
  have hm := hq.mul_const ((n:ℝ)*(p/(p-1)))
  unfold bareIntegrand65
  refine ⟨(he.add hm).div_const p,?_⟩
  rw [integral_div,integral_add he hm,integral_mul_const]
  rfl

theorem barePoint65 (hb : 1 < b) (hr : 1 ≤ r) (hp : 1 < p)
    (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) (hy : ∀ j, ‖y j‖ < 1) :
    HasDerivAt (fun t => tilt63 b t y * polynomialDensity (r*t) P y)
      (tilt63 b p y * bareIntegrand65 p (r*p) P y) p := by
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  have h := (tilt_deriv63 hb hp y hy).mul (power_deriv63 hk (hasDerivAt_const p (eval y P)))
  have hv : 0 < ∏ j, diskV p (y j) := Finset.prod_pos fun j _ => diskV_pos p (hy j)
  unfold bareIntegrand65 polynomialDensity
  have ha := point_identity63 (u := eval y P) (A := tilt63 b p y) (v := 0) hp hr hv n
  simp only [mul_zero,Complex.zero_re,zero_div,add_zero] at ha h
  rw [← ha]
  exact h

theorem bareMeas65 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :
    Measurable (bareIntegrand65 p κ P) := by
  have c := P.continuous_eval.measurable
  unfold bareIntegrand65 ent polynomialDensity diskV
  fun_prop

theorem bareBound65 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) {a c : ℝ} (ha : 1 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Set.Icc a c, ∀ y : Fin n → ℂ, ‖y‖ ≤ 1 →
      let Q := P
      let q := polynomialDensity (r*t) Q y
      q ≤ M ∧ ‖q*Real.log q‖ ≤ M := by
  let K := Icc a c ×ˢ Metric.closedBall (0 : Fin n → ℂ) 1
  have k : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ht (t : ℝ) (h : a ≤ t) : 1 < r*t :=
    one_lt_mul_of_le_of_lt hr (ha.trans_le h)
  let F := fun z : ℝ × (Fin n → ℂ) => eval z.2 P
  have cf : ContinuousOn F K := (P.continuous_eval.comp continuous_snd).continuousOn
  have cr : ContinuousOn (fun z : ℝ × (Fin n → ℂ) => r*z.1) K := by fun_prop
  have cq := cf.norm.rpow cr (fun z hz => Or.inr (zero_lt_one.trans (ht z.1 hz.1.1)))
  obtain ⟨A,hA⟩ := k.bddAbove_image cq
  obtain ⟨B,hB⟩ := k.bddAbove_image (Real.continuous_mul_log.comp_continuousOn cq).norm
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro t ht' y hy Q q
  have hz : (t,y) ∈ K := ⟨ht',by simpa [Metric.mem_closedBall] using hy⟩
  have a1 : q ≤ A := hA ⟨(t,y),hz,rfl⟩
  have a2 : ‖q*log q‖ ≤ B := hB ⟨(t,y),hz,rfl⟩
  refine ⟨a1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    a2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem bareMajor65 {n : ℕ} {p b a c κ M : ℝ} (hb : 1 < b) (ha : 1 < a)
    (hl : a ≤ p) (hc : p ≤ c) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ)
    (hy : ∀ j, ‖y j‖ < 1)
    (h : let q := polynomialDensity κ P y
         q ≤ M ∧ ‖q*log q‖ ≤ M) :
    ‖bareIntegrand65 p κ P y‖ ≤ major63 n a c M (log (∏ j, diskV b (y j))) := by
  let q := polynomialDensity κ P y
  let V := fun t => ∏ j, diskV t (y j)
  have hp := ha.trans_le hl
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := hp0.trans_le hc
  have hn : 0 ≤ q := polynomial_nonneg κ P y
  have hM : 0 ≤ M := hn.trans h.1
  have hv (t : ℝ) : 0 < V t := Finset.prod_pos fun j _ => diskV_pos t (hy j)
  have he (t : ℝ) : log (V t) = t * ∑ j, log (1-‖y j‖^2) := by
    rw [show V t = ∏ j, diskV t (y j) from rfl,
      log_prod _ _ (fun j _ => (diskV_pos t (hy j)).ne'), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact log_rpow (by nlinarith [hy j,norm_nonneg (y j)] : 0 < 1-‖y j‖^2) t
  have hlog : ‖log (V p)‖ ≤ c*‖log (V b)‖ := by
    rw [he,he b,norm_mul,norm_mul,Real.norm_of_nonneg hp0.le,Real.norm_of_nonneg hb0.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right hc0.le hb.le)) (norm_nonneg _)
  have hent : ‖ent q (V p)‖ ≤ M + M*(c*‖log (V b)‖) := by
    have eq : ent q (V p) = q*log q + q*log (V p) := by
      by_cases hz : q = 0
      · simp [ent,hz]
      rw [ent,log_mul hz (hv p).ne',mul_add]
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add h.2 ?_)
    rw [norm_mul,Real.norm_of_nonneg hn]
    exact mul_le_mul h.1 hlog (norm_nonneg _) hM
  have hd : p/(p-1) ≤ c/(a-1) :=
    (div_le_div_of_nonneg_right hc (sub_pos.mpr hp).le).trans
      (div_le_div_of_nonneg_left hc0.le (sub_pos.mpr ha) (sub_le_sub_right hl 1))
  unfold bareIntegrand65 major63
  rw [norm_div,Real.norm_of_nonneg hp0.le]
  refine (div_le_self (norm_nonneg _) hp.le).trans ?_
  refine le_trans ((norm_add_le _ _).trans (add_le_add hent ?_)) (le_add_of_nonneg_right (by positivity))
  · change ‖q*((n:ℝ)*(p/(p-1)))‖ ≤ _
    have ht := sub_pos.mpr hp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ q*((n:ℝ)*(p/(p-1))))]
    exact mul_le_mul h.1 (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) (by positivity) hM

set_option maxHeartbeats 600000 in
theorem bare_deriv65 (hr : 1 ≤ r) (hp : 1 < p) (P : MvPolynomial (Fin n) ℂ) :
    HasDerivAt (bareMass65 r P) (bareSlope65 p (r*p) P (bareMass65 r P p)) p := by
  let ε := (p-1)/2
  let b := p-ε
  let c := p+ε
  have hε : 0 < ε := by unfold ε; linarith
  have hb : 1 < b := by unfold b ε; linarith
  have ht (t : ℝ) (h : t ∈ Metric.ball p ε) : t ∈ Set.Icc b c := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h
    unfold b c
    constructor <;> linarith
  have hk := hp.trans_le (le_mul_of_one_le_left (by linarith : 0 ≤ p) hr)
  letI := bergman_law_probability n hb
  let μ := bergmanLaw n b
  let F := fun t (y : Fin n → ℂ) => tilt63 b t y * polynomialDensity (r*t) P y
  let G := fun t (y : Fin n → ℂ) => tilt63 b t y * bareIntegrand65 t (r*t) P y
  let K := ((c-1)/(b-1))^n
  obtain ⟨M,hM,h⟩ := bareBound65 hr P (c := c) hb
  let L := fun y : Fin n → ℂ => log (∏ j, diskV b (y j))
  let B := fun y => K * major63 n b c M (L y)
  have hi : Integrable L μ := product_log_integrable n hb (disk_log_integrable hb)
  have ib : Integrable B μ :=
    ((((integrable_const M).add ((hi.norm.const_mul c).const_mul M)).add
      (integrable_const (M*(n*(c/(b-1)))))).add (integrable_const (M/2))).const_mul K
  have mf (t) : Measurable (F t) := by
    unfold F polynomialDensity
    apply (tilt_meas63 n b t).mul
    have e := P.continuous_eval.measurable
    fun_prop
  have im : Integrable (F p) μ := by
    apply (integrable_const (K*M)).mono' (mf p).aestronglyMeasurable
    filter_upwards [interior_ae n hb] with y hy
    have t := ht p (Metric.mem_ball_self hε)
    unfold F
    rw [norm_mul,norm_of_nonneg (polynomial_nonneg _ _ _)]
    exact mul_le_mul (tilt_bound63 hb t.1 t.2 y hy)
      (h p t y ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (hy j).le)).1
      (polynomial_nonneg _ _ _) ((norm_nonneg _).trans (tilt_bound63 hb t.1 t.2 y hy))
  have mg : Measurable (G p) := (tilt_meas63 n b p).mul (bareMeas65 _ _ _)
  have bd : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball p ε, ‖G t y‖ ≤ B y := by
    filter_upwards [interior_ae n hb] with y hy
    intro t ht'
    have s := ht t ht'
    have j := tilt_bound63 hb s.1 s.2 y hy
    unfold G
    rw [norm_mul]
    exact mul_le_mul j (bareMajor65 hb hb s.1 s.2 _ y hy
      (h t s y ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (hy i).le)))
      (norm_nonneg _) ((norm_nonneg _).trans j)
  have diff : ∀ᵐ y ∂μ, ∀ t ∈ Metric.ball p ε, HasDerivAt (F · y) (G t y) t := by
    filter_upwards [interior_ae n hb] with y hy
    exact fun t st => barePoint65 hb hr (hb.trans_le (ht t st).1) P y hy
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hε
    (Eventually.of_forall fun t => (mf t).aestronglyMeasurable) im mg.aestronglyMeasurable bd ib diff).2
  have eg : (∫ y, G p y ∂μ) = bareSlope65 p (r*p) P (bareMass65 r P p) :=
    (tilt_integral63 hb hp (bareIntegrand65 p (r*p) P)).symm.trans
      (bareInt65 hp hk _).2
  rw [eg] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hp] with t ht'
  exact tilt_integral63 hb ht' _

#print axioms bare_deriv65
end Helson

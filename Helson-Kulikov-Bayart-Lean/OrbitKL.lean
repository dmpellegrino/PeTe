import EscapeProduct
noncomputable section
namespace Helson
open MeasureTheory Real Set intervalIntegral
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

def orbit (t : ℝ) (y : Fin n → ℂ) := spin (fun _ => t) y
def orbitMean (f : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) :=
  (∫ t in Icc (-π) π, f (orbit t y))/(2*π)

theorem orbit_cont : Continuous (Function.uncurry (orbit (n := n))) := by
  unfold Function.uncurry orbit spin
  fun_prop

theorem orbit_cont_mean (cq : Continuous q) : Continuous (orbitMean q) := by
  let F : (Fin n → ℂ) → ℝ → ℝ := fun y t => q (orbit t y)
  have hc : Continuous (fun z : (Fin n → ℂ) × ℝ => orbit z.2 z.1) := by
    apply continuous_pi
    intro i
    simp only [orbit,spin]
    fun_prop
  have h : Continuous F.uncurry := by
    change Continuous (q ∘ fun z : (Fin n → ℂ) × ℝ => orbit z.2 z.1)
    exact cq.comp hc
  have e : orbitMean q = fun y => (∫ t in (-π)..π, q (orbit t y))/(2*π) := by
    funext y
    rw [orbitMean,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le
      (by linarith [pi_pos] : -π ≤ π)]
  rw [e]
  exact (continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := F) h (-π) π).div_const _

theorem orbit_fixed (q : (Fin n → ℂ) → ℝ) (t : ℝ) (y : Fin n → ℂ) :
    orbitMean q (orbit t y) = orbitMean q y := by
  let F := fun s => q (orbit s y)
  have hF : Function.Periodic F (2*π) := by
    intro s
    have he : Complex.exp (((s+2*π : ℝ) : ℂ) * Complex.I) = Complex.exp (s*Complex.I) := by
      rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
      exact Complex.exp_mul_I_periodic _
    apply congrArg q
    funext j
    simp only [orbit,spin,he]
  have h := hF.intervalIntegral_add_eq (t + -π) (-π)
  rw [show t + -π + 2*π = t + π by ring, show -π + 2*π = π by ring,
    ← intervalIntegral.integral_comp_add_left F t] at h
  have he (s : ℝ) : q (orbit s (orbit t y)) = F (t+s) := by
    unfold F orbit
    rw [← spin_add]
    rfl
  have hp : -π ≤ π := by linarith [pi_pos]
  unfold orbitMean
  simp_rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp]
  exact congrArg (fun x => x/(2*π)) h

theorem orbit_pos (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) (y : Fin n → ℂ)
    (hy : 0 < q y) : 0 < orbitMean q y := by
  have h : -π < π := by linarith [pi_pos]
  rw [orbitMean,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h.le]
  apply div_pos _ two_pi_pos
  apply intervalIntegral.integral_pos h (cq.comp (orbit_cont.comp
    (continuous_id.prodMk continuous_const))).continuousOn (fun _ _ => hq _)
  exact ⟨0,⟨neg_nonpos.mpr pi_pos.le,pi_pos.le⟩,by change 0 < q (orbit 0 y); rw [show orbit 0 y = y by funext j; simp [orbit,spin]]; exact hy⟩

theorem orbit_nonneg (hq : ∀ y, 0 ≤ q y) (y : Fin n → ℂ) : 0 ≤ orbitMean q y :=
  div_nonneg (integral_nonneg fun _ => hq _) two_pi_pos.le

#print axioms orbit_fixed
#print axioms orbit_pos
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p : ℝ} {q f : (Fin n → ℂ) → ℝ}

theorem orbit_transfer (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (mf : Measurable f) (hf : ∀ t y, f (orbit t y) = f y)
    (hi : Integrable (fun y => orbitMean q y * f y) (bergmanLaw n p)) :
    Integrable (fun y => q y * f y) (bergmanLaw n p) ∧
    (∫ y, q y * f y ∂bergmanLaw n p) = ∫ y, orbitMean q y * f y ∂bergmanLaw n p := by
  letI := bergman_law_probability n hp
  let ν := (volume : Measure ℝ).restrict (Icc (-π) π)
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hn : ν.real univ = 2*π := by
    simp [ν,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (show 0 ≤ π - -π by linarith [pi_pos])]
    ring_nf
    exact ENNReal.toReal_ofReal (by positivity)
  haveI : NeZero ν := ⟨fun h => by rw [h] at hn; simp [Measure.real] at hn; linarith [pi_pos]⟩
  let μ := bergmanLaw n p
  let F := fun t y => q (orbit t y) * f y
  have m : Measurable F.uncurry := (cq.measurable.comp orbit_cont.measurable).mul
    (mf.comp measurable_snd)
  have ht (y : Fin n → ℂ) : Integrable (fun t => F t y) ν :=
    ((cq.comp ((orbit_cont (n := n)).comp (continuous_id.prodMk (continuous_const (y := y))))).mul
      continuous_const).integrableOn_Icc
  have e (y) : (∫ t, q (orbit t y) ∂ν) = 2*π*orbitMean q y := by
    rw [orbitMean,mul_div_cancel₀ _ two_pi_pos.ne']
  have hh : Integrable F.uncurry (ν.prod μ) := by
    apply (integrable_prod_iff' m.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall ht, (hi.norm.const_mul (2*π)).congr ?_⟩
    filter_upwards with y
    simp only [Function.uncurry,F,norm_mul,Real.norm_of_nonneg (hq _),
      Real.norm_of_nonneg (orbit_nonneg hq _),integral_mul_const,e,mul_assoc]
  have ha : ∀ᵐ t ∂ν, Integrable (F t) μ := (integrable_prod_iff hh.aestronglyMeasurable).mp hh |>.1
  obtain ⟨t,ht'⟩ := ha.exists
  have me := cq.measurable.mul mf
  have hT (t : ℝ) : MeasurePreserving (orbit t) μ μ := spin_bergman hp _
  have eq (t) : F t = (fun y => q y * f y) ∘ orbit t := by
    funext y
    simp [F,hf]
  rw [eq] at ht'
  refine ⟨((hT t).integrable_comp me.aestronglyMeasurable).mp ht',?_⟩
  have E (u) : (∫ y, F u y ∂μ) = ∫ y, q y * f y ∂μ := by
    have h := integral_map (hT u).measurable.aemeasurable
      (me.aestronglyMeasurable (μ := Measure.map (orbit u) μ))
    rw [(hT u).map_eq] at h
    rw [eq]
    exact h.symm
  have h := integral_integral_swap (f := F) hh
  simp_rw [E,integral_const,hn,smul_eq_mul] at h
  apply mul_left_cancel₀ two_pi_pos.ne'
  refine h.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [F,integral_mul_const,e,mul_assoc]

#print axioms orbit_transfer
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

def orbitGain (p : ℝ) (q : (Fin n → ℂ) → ℝ) :=
  jointDeficit p (orbitMean q) - jointDeficit p q

theorem orbit_mass (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) :
    (∫ y, orbitMean q y ∂bergmanLaw n p) = ∫ y, q y ∂bergmanLaw n p := by
  have h := orbit_transfer hp cq hq (measurable_const (a := (1:ℝ))) (fun _ _ => rfl)
    ((joint_cont_integrable hp (orbit_cont_mean cq)).mul_const 1)
  simpa using h.2.symm

theorem orbit_entropy (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) :
    Integrable (fun y => q y * log (q y / orbitMean q y)) (bergmanLaw n p) ∧
    (∫ y, q y * log (q y / orbitMean q y) ∂bergmanLaw n p) = orbitGain p q := by
  let V := fun y : Fin n → ℂ => ∏ j, diskV p (y j)
  let f := fun y => log (orbitMean q y * V y)
  have cm := orbit_cont_mean cq
  have mf : Measurable f := by unfold f V diskV; fun_prop
  have hf (t y) : f (orbit t y) = f y := by
    have hv : V (orbit t y) = V y := by
      apply Finset.prod_congr rfl
      intro j _
      change diskV p (turn t (y j)) = _
      rw [diskV,turn_norm]
      rfl
    simp only [f,orbit_fixed,hv]
  have hi := joint_ent_integrable hp cq hq
  obtain ⟨hj,ej⟩ := orbit_transfer hp cq hq mf hf
    (joint_ent_integrable hp cm (orbit_nonneg hq))
  have eq : (fun y => q y * log (q y / orbitMean q y)) =ᵐ[bergmanLaw n p]
      (fun y => ent (q y) (V y) - q y * f y) := by
    filter_upwards [interior_ae n hp] with y hy
    by_cases h : q y = 0
    · simp [ent,h]
    have hm := orbit_pos cq hq y (lt_of_le_of_ne (hq y) (Ne.symm h))
    have hv : 0 < V y := Finset.prod_pos fun j _ => diskV_pos p (hy j)
    unfold ent f
    rw [log_div h hm.ne',log_mul h hv.ne',log_mul hm.ne' hv.ne']
    ring
  refine ⟨(hi.sub hj).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub hi hj,ej]
  unfold orbitGain jointDeficit deficit ent
  unfold f V
  ring

#print axioms orbit_mass
#print axioms orbit_entropy
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real
variable {n : ℕ} {p : ℝ} {q r : (Fin n → ℂ) → ℝ}

def orbitRoot (r : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) := √(r y)
def orbitTest (r : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) :=
  1 + orbitRoot r y / orbitMean (orbitRoot r) y

theorem test_one (r : (Fin n → ℂ) → ℝ) (y : Fin n → ℂ) : 1 ≤ orbitTest r y :=
  le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) (orbit_nonneg (fun _ => sqrt_nonneg _) _))

theorem test_meas (cr : Continuous r) : Measurable (orbitTest r) :=
  measurable_const.add (cr.sqrt.measurable.div (orbit_cont_mean cr.sqrt).measurable)

theorem test_mean (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1) (cr : Continuous r) :
    Integrable (fun y => orbitTest r y * orbitMean q y) (bergmanLaw n p) ∧
    (∫ y, orbitTest r y * orbitMean q y ∂bergmanLaw n p) ≤ 2 := by
  let u := orbitRoot r
  let f := fun y => orbitMean q y / orbitMean u y
  have cu : Continuous u := cr.sqrt
  have nu : ∀ y, 0 ≤ u y := fun _ => sqrt_nonneg _
  have mf : Measurable f := (orbit_cont_mean cq).measurable.div (orbit_cont_mean cu).measurable
  have hf (t y) : f (orbit t y) = f y := by simp only [f,orbit_fixed]
  have iq := joint_cont_integrable hp (orbit_cont_mean cq)
  have h (y) : 0 ≤ orbitMean u y * f y ∧ orbitMean u y * f y ≤ orbitMean q y := by
    by_cases hz : orbitMean u y = 0
    · simp [hz,orbit_nonneg hq y]
    unfold f
    rw [mul_div_cancel₀ _ hz]
    exact ⟨orbit_nonneg hq _,le_rfl⟩
  have hi : Integrable (fun y => orbitMean u y * f y) (bergmanLaw n p) := by
    apply iq.mono' ((orbit_cont_mean cu).measurable.mul mf).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (h y).1]
    exact (h y).2
  obtain ⟨ij,ej⟩ := orbit_transfer hp cu nu mf hf hi
  have eq : (fun y => orbitTest r y * orbitMean q y) =
      fun y => orbitMean q y + u y * f y := by
    funext y
    unfold orbitTest f u
    ring
  rw [eq]
  refine ⟨iq.add ij,?_⟩
  have he := integral_mono hi iq (fun y => (h y).2)
  rw [integral_add iq ij,ej]
  rw [orbit_mass hp cq hq,nq] at he ⊢
  linarith

#print axioms test_mean
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real
variable {n : ℕ} {p : ℝ} {q r : (Fin n → ℂ) → ℝ}

theorem test_dom (cr : Continuous r) (hr : ∀ y, 0 ≤ r y) (y : Fin n → ℂ) :
    r y / orbitTest r y ≤ orbitRoot r y * orbitMean (orbitRoot r) y := by
  have ht := zero_lt_one.trans_le (test_one r y)
  rcases (hr y).eq_or_lt with h|h
  · rw [← h,zero_div]
    exact mul_nonneg (sqrt_nonneg _) (orbit_nonneg (fun _ => sqrt_nonneg _) _)
  have hm : 0 < orbitMean (orbitRoot r) y :=
    orbit_pos cr.sqrt (fun _ => sqrt_nonneg _) y (sqrt_pos.mpr h)
  apply (div_le_iff₀ ht).mpr
  rw [orbitTest,mul_add,mul_one,mul_assoc,mul_div_cancel₀ _ hm.ne']
  have he : orbitRoot r y * orbitRoot r y = r y := mul_self_sqrt (hr y)
  rw [he]
  exact le_add_of_nonneg_left (mul_nonneg (sqrt_nonneg _) hm.le)

theorem test_gap (hp : 1 < p) (cq : Continuous q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1)
    (cr : Continuous r) (hr : ∀ y, 0 ≤ r y) (nr : ∫ y, r y ∂bergmanLaw n p = 1)
    (ac : ∀ᵐ y ∂bergmanLaw n p, 0 < q y → 0 < r y)
    (ik : Integrable (fun y => q y * log (q y/r y)) (bergmanLaw n p))
    {a : ℝ} (ha : 0 < a) :
    (∫ y, q y * max 0 (log a - log (orbitTest r y)) ∂bergmanLaw n p) ≤
      (∫ y, q y * log (q y/r y) ∂bergmanLaw n p) + log (1+a*commonOverlap p r) := by
  let h := fun y => 1+a/orbitTest r y
  have mh : Measurable h := measurable_const.add (measurable_const.div (test_meas cr))
  have h1 (y) : 1 ≤ h y := le_add_of_nonneg_right
    (div_nonneg ha.le (zero_le_one.trans (test_one r y)))
  have hu (y) : h y ≤ 1+a := add_le_add le_rfl (div_le_self ha.le (test_one r y))
  have ir := joint_cont_integrable hp cr
  have ih : Integrable (fun y => h y * r y) (bergmanLaw n p) := by
    apply (ir.const_mul (1+a)).mono' (mh.mul cr.measurable).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (h1 y)) (hr y))]
    exact mul_le_mul_of_nonneg_right (hu y) (hr y)
  have hz : 0 < ∫ y, h y * r y ∂bergmanLaw n p :=
    lt_of_lt_of_le (by rw [nr]; exact zero_lt_one)
      (integral_mono ir ih (fun y => le_mul_of_one_le_left (hr y) (h1 y)))
  have ij := joint_cont_integrable hp (cr.sqrt.mul (orbit_cont_mean cr.sqrt))
  have e : (∫ y, h y*r y ∂bergmanLaw n p) ≤ 1+a*commonOverlap p r := by
    let J := fun y => orbitRoot r y * orbitMean (orbitRoot r) y
    have iJ : Integrable J (bergmanLaw n p) := ij
    have b := integral_mono ih (ir.add (iJ.const_mul a)) (by
      intro y
      change (1+a/orbitTest r y)*r y ≤ r y + a*J y
      rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (test_dom cr hr y) ha.le))
    simp only [Pi.add_apply] at b
    rw [integral_add ir (iJ.const_mul a),integral_const_mul,nr] at b
    exact b
  have iq := joint_cont_integrable hp cq
  have ib : Integrable (fun y => q y*log (h y)) (bergmanLaw n p) := by
    apply (iq.mul_const (log (1+a))).mono' (cq.measurable.mul mh.log).aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (hq y) (log_nonneg (h1 y)))]
    exact mul_le_mul_of_nonneg_left (log_le_log (zero_lt_one.trans_le (h1 y)) (hu y)) (hq y)
  refine le_trans ?_ ((angular_test q r h iq nq (Filter.Eventually.of_forall hq)
    (Filter.Eventually.of_forall hr) ac ih hz (Filter.Eventually.of_forall h1)
    mh.aemeasurable ik).trans (add_le_add le_rfl (log_le_log hz e)))
  have le (y) : max 0 (log a - log (orbitTest r y)) ≤ log (h y) := by
    have ht := zero_lt_one.trans_le (test_one r y)
    rw [← log_div ha.ne' ht.ne']
    exact max_le (log_nonneg (h1 y)) (log_le_log (div_pos ha ht) (le_add_of_nonneg_left zero_le_one))
  apply integral_mono _ ib (fun y => mul_le_mul_of_nonneg_left (le y) (hq y))
  apply ib.mono' (cq.measurable.mul (measurable_const.max
    (measurable_const.sub (test_meas cr).log))).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_nonneg (hq y) (le_max_left _ _))]
  exact mul_le_mul_of_nonneg_left (le y) (hq y)

#print axioms test_gap
end Helson
end
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ R : ℝ}

theorem polynomial_scale_gap (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hr : 1 ≤ R)
    (ho : √(cutoff R)*commonOverlap p (tensorDensity (polynomialMarginal p κ P)) ≤
      80 * exp (2*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P))) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    let r := tensorDensity g
    let L := marginalLoss p g
    (∫ y, q y * max 0 (log (cutoff R)/2 - log (orbitTest r y)) ∂bergmanLaw n p) ≤
      L + log (1+80*exp (2*stabilityConstant 1632*L)) := by
  let q := polynomialDensity κ P
  let g := polynomialMarginal p κ P
  let r := tensorDensity g
  have cq := polynomial_cont hk P
  have hq := polynomial_nonneg κ P
  have cg := poly_marginal_cont hp hk P
  have mg := fun j => (cg j).measurable
  have ng := poly_marginal_mass hp hk P hn
  have hg := poly_marginal_nonneg p κ P
  have cr : Continuous r := continuous_finset_prod _ (fun j _ => (cg j).comp (continuous_apply j))
  have nr := tensor_mass hp g ng
  have hnr : ∀ y, 0 ≤ r y := fun y => Finset.prod_nonneg (fun j _ => hg j _)
  have hm : HasMarginals p q g := coord_marginal hp _ cq hq hn
  obtain ⟨hi,he⟩ := ratio_bounded hp hm cq.measurable hq mg hg (joint_bdd hp cq)
    (fun j => disk_bdd hp (cg j))
  have hc : 0 < cutoff R := mul_pos (zero_lt_one.trans_le hr)
    (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hr)) _)
  have h := test_gap hp cq hq hn cr hnr nr (tensor_ac hm mg cq.measurable) hi (sqrt_pos.mpr hc)
  rw [log_sqrt hc.le,he] at h
  have h0 : 0 ≤ commonOverlap p r := integral_nonneg fun _ =>
    mul_nonneg (sqrt_nonneg _) (div_nonneg (integral_nonneg fun _ => sqrt_nonneg _) two_pi_pos.le)
  exact h.trans (add_le_add (sub_le_self _ (disk_joint hp hk hu P hn))
    (log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sqrt_nonneg _) h0))
      (add_le_add le_rfl ho)))

#print axioms polynomial_scale_gap
end Helson

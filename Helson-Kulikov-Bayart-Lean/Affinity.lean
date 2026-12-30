import Helson
noncomputable section
namespace Helson
open MeasureTheory Finset
variable {n : ℕ} {p s : ℝ}

theorem product_integral {Y : Type*} [m : MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (f : Fin n → Y → ℝ) :
    (∫ y, ∏ j, f j (y j) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∏ j, ∫ x, f j x ∂μ := by
  letI : MeasureSpace Y := ⟨μ⟩
  haveI : SigmaFinite (volume : Measure Y) := inferInstanceAs (SigmaFinite μ)
  exact integral_fin_nat_prod_eq_prod (E := fun _ => Y) f

theorem sqrt_product (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Real.sqrt (∏ j, f j) = ∏ j, Real.sqrt (f j) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (Real.finset_prod_rpow univ f (fun i _ => hf i) _).symm

def tensorDensity (g : Fin n → ℂ → ℝ) (y : Fin n → ℂ) := ∏ j, g j (y j)

theorem tensor_mass (hp : 1 < p) (g : Fin n → ℂ → ℝ)
    (h : ∀ j, ∫ z, g j z ∂bergman p = 1) :
    ∫ y, tensorDensity g y ∂bergmanLaw n p = 1 := by
  letI := bergman_probability hp
  unfold tensorDensity bergmanLaw
  rw [product_integral (bergman p) g]
  simp [h]

def affinity (p : ℝ) (g : ℂ → ℝ) (t : ℝ) :=
  ∫ z, Real.sqrt (g z) * Real.sqrt (g (turn t z)) ∂bergman p

theorem affinity_nonneg (p : ℝ) (g : ℂ → ℝ) (t : ℝ) : 0 ≤ affinity p g t :=
  integral_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem affinity_meas (hp : 1 < p) (g : ℂ → ℝ) (hg : Measurable g) :
    Measurable (affinity p g) := by
  letI := bergman_probability hp
  have ht : Measurable (fun z : ℝ × ℂ => turn z.1 z.2) := by
    unfold turn
    fun_prop
  have h : StronglyMeasurable (Function.uncurry (fun t z =>
      Real.sqrt (g z) * Real.sqrt (g (turn t z)))) :=
    ((hg.comp measurable_snd).sqrt.mul (hg.comp ht).sqrt).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem affinity_le_one (p : ℝ) (g : ℂ → ℝ) (hg : Measurable g)
    (hn : ∫ z, g z ∂bergman p = 1) (h0 : ∀ z, 0 ≤ g z) (t : ℝ) :
    affinity p g t ≤ 1 := by
  have hi : Integrable g (bergman p) := by
    by_contra hh
    rw [integral_undef hh] at hn
    norm_num at hn
  have ht := turn_bergman p t
  have hj := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : (∫ z, (g ∘ turn t) z ∂bergman p) = 1 := by
    have h := integral_map ht.measurable.aemeasurable (hg.aestronglyMeasurable (μ := Measure.map (turn t) (bergman p)))
    rw [ht.map_eq, hn] at h
    exact h.symm
  let f := fun z => Real.sqrt (g z) * Real.sqrt (g (turn t z))
  have hle : f ≤ fun z => (g z + (g ∘ turn t) z)/2 := by
    intro z
    dsimp [f]
    nlinarith [Real.sq_sqrt (h0 z), Real.sq_sqrt (h0 (turn t z)),
      sq_nonneg (Real.sqrt (g z)-Real.sqrt (g (turn t z)))]
  have hf : Integrable f (bergman p) := by
    apply ((hi.add hj).div_const 2).mono' (hg.sqrt.mul (hg.comp ht.measurable).sqrt).aestronglyMeasurable
    filter_upwards with z
    change ‖f z‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f z from
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact hle z
  have hm := integral_mono hf ((hi.add hj).div_const 2) hle
  simp only [Pi.add_apply] at hm
  rw [integral_div, integral_add hi hj, hn, he] at hm
  unfold affinity
  exact hm.trans (by norm_num)

theorem angle_formula (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ t, f t ∂angleMeasure s) =
    ∫ t in Set.Icc (-Real.pi) Real.pi, f t * poissonDensity s t := by
  unfold angleMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (poisson_cont hs).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (poisson_positive hs _).le, smul_eq_mul, mul_comm]

theorem affinity_integrable (hp : 1 < p) (hs : 0 < s) (g : ℂ → ℝ)
    (hg : Measurable g) (hn : ∫ z, g z ∂bergman p = 1) (h0 : ∀ z, 0 ≤ g z) :
    IntegrableOn (fun t => affinity p g t * poissonDensity s t) (Set.Icc (-Real.pi) Real.pi) := by
  apply (poisson_cont hs).integrableOn_Icc.mono'
    ((affinity_meas hp g hg).mul (poisson_cont hs).measurable).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (affinity_nonneg p g t) (poisson_positive hs t).le)]
  exact mul_le_of_le_one_left (poisson_positive hs t).le (affinity_le_one p g hg hn h0 t)

theorem tensor_factor (hp : 1 < p) (hs : 0 < s) (g : Fin n → ℂ → ℝ)
    (hn : ∀ j, ∫ z, g j z ∂bergman p = 1) (h0 : ∀ j z, 0 ≤ g j z) :
    (∫ x, overlap (tensorDensity g ∘ Prod.fst) (exchangeEquiv n) x
      ∂paired (bergmanLaw n p) s) =
      ∏ j, ∫ t, affinity p (g j) t ∂angleMeasure s := by
  letI := bergman_probability hp
  letI := angle_probability hs
  letI := bergman_law_probability n hp
  letI := angle_law_probability n hs
  have hi : Integrable (tensorDensity g ∘ Prod.fst) (paired (bergmanLaw n p) s) := by
    by_contra hh
    have h := (paired_integral (bergmanLaw n p) hs (tensorDensity g)).trans (tensor_mass hp g hn)
    exact zero_ne_one ((integral_undef hh).symm.trans h)
  have ho := overlap_integrable (bergman_exchange (n := n) hp hs)
    (tensorDensity g ∘ Prod.fst) hi
    (fun x => Finset.prod_nonneg (s := univ) (fun j _ => h0 j (x.1 j)))
  have he (t : Fin n → ℝ) :
      (∫ y, overlap (tensorDensity g ∘ Prod.fst) (exchangeEquiv n) (y,t)
        ∂bergmanLaw n p) = ∏ j, affinity p (g j) (t j) := by
    let F := fun j z => Real.sqrt (g j z) * Real.sqrt (g j (turn (t j) z))
    apply Eq.trans _ (product_integral (bergman p) F)
    apply integral_congr_ae
    filter_upwards with y
    change Real.sqrt (∏ j, g j (y j)) * Real.sqrt (∏ j, g j (turn (t j) (y j))) = _
    rw [sqrt_product _ (fun j => h0 j _), sqrt_product _ (fun j => h0 j _), ← prod_mul_distrib]
  unfold paired at ho ⊢
  rw [integral_prod_symm _ ho]
  simp_rw [he]
  exact product_integral (angleMeasure s) (fun j => affinity p (g j))

theorem tensor_correlation {n : ℕ} {p : ℝ} (hp : 1 < p)
    (q : (Fin n → ℂ) → ℝ) (hq : ∀ x, 0 ≤ q x)
    (f : Fin n → ℂ → ℝ) (mf : ∀ j, Measurable (f j))
    (nf : ∀ j, ∫ z, f j z ∂bergman p = 1) (hf : ∀ j z, 0 ≤ f j z)
    (a K e : Fin n → ℝ) (B : ℝ → ℝ)
    {c C L R : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hl : 0 ≤ L)
    (ha : ∀ j, 0 ≤ a j) (hk : ∀ j, 1 ≤ K j)
    (hr : 1 ≤ R) (eq : scale a K (1/R) = (Real.log R)^4)
    (budget : ∑ j, e j ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (nq : ∫ x, q x ∂(bergmanLaw n p) = 1)
    (ac : ∀ᵐ x ∂(bergmanLaw n p), 0 < q x → 0 < tensorDensity f x)
    (ik : Integrable (fun x => q x * Real.log (q x / tensorDensity f x)) (bergmanLaw n p))
    (kl : (∫ x, q x * Real.log (q x/tensorDensity f x) ∂(bergmanLaw n p)) ≤ L)
    (gap : ∀ j, ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      c*a j*min 1 ((K j)^2*t^2) - e j ≤ 1-affinity p (f j) t)
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      |B s|^2 ≤ ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/(c*(1/(20*Real.pi))))^(1/4 : ℝ) := by
  have mv : Measurable (tensorDensity f) :=
    Finset.measurable_prod univ (fun j _ => (mf j).comp (measurable_pi_apply j))
  refine bergman_correlation hp q (tensorDensity f) mv hq
    (fun y => prod_nonneg fun j _ => hf j _) a K e
    (fun s j => ∫ t, affinity p (f j) t ∂angleMeasure s) B
    hc hC hl ha hk hr eq budget hi nq (tensor_mass hp f nf) ac ik kl
    (fun s hs => tensor_factor hp hs.1 f nf hf) (fun j => affinity p (f j))
    (fun j => affinity_nonneg p (f j))
    (fun s hs j => affinity_integrable hp hs.1 (f j) (mf j) (nf j) (hf j))
    (fun s hs j => angle_formula hs.1 _) gap hz

#print axioms product_integral
#print axioms sqrt_product
#print axioms tensor_mass
#print axioms affinity_nonneg
#print axioms affinity_meas
#print axioms affinity_le_one
#print axioms angle_formula
#print axioms affinity_integrable
#print axioms tensor_factor
#print axioms tensor_correlation
end Helson

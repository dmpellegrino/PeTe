import Angular
noncomputable section
namespace Helson
open MeasureTheory Finset
open scoped ComplexConjugate Real

theorem shift_disk {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) : ‖shift w z‖ ≤ 1 := by
  have h : ‖z-w‖^2 ≤ ‖1-conj w*z‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
      Complex.normSq_one, one_mul, Complex.conj_re, map_mul,
      Complex.normSq_eq_norm_sq (conj w), Complex.normSq_eq_norm_sq z,
      Complex.normSq_eq_norm_sq w, RCLike.norm_conj, mul_comm z]
    nlinarith [mul_nonneg (show 0 ≤ 1-‖w‖^2 by nlinarith [norm_nonneg w])
      (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z])]
  rw [shift, norm_div]
  exact div_le_one_of_le₀ (by nlinarith [norm_nonneg (1-conj w*z)]) (norm_nonneg _)

theorem disk_ae (p : ℝ) : ∀ᵐ z ∂bergman p, ‖z‖ ≤ 1 := by
  unfold bergman
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rwa [Metric.mem_closedBall, dist_zero_right] at hz

theorem test_rotation (p : ℝ) (g : ℂ → ℝ) (hg : Measurable g)
    (hn : ∫ z, g z ∂bergman p = 1) {w : ℂ} (hw : ‖w‖ < 1) (t : ℝ) :
    ‖(∫ z, (g z : ℂ)*shift w (turn t z) ∂bergman p) -
      (∫ z, (g z : ℂ)*shift w z ∂bergman p)‖ ≤
        ∫ z, |g z - g (turn t z)| ∂bergman p := by
  have hi : Integrable g (bergman p) := by
    by_contra hh
    rw [integral_undef hh] at hn
    norm_num at hn
  have ht := turn_bergman p t
  have hj := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  let F := fun z => shift w (turn t z)
  have mf : Measurable F := by unfold F shift turn; fun_prop
  have bf : ∀ᵐ z ∂bergman p, ‖F z‖ ≤ 1 := by
    filter_upwards [disk_ae p] with z hz
    exact shift_disk hw (by rwa [turn_norm])
  have aux (v : ℂ → ℝ) (mv : Measurable v) (iv : Integrable v (bergman p)) :
      Integrable (fun z => (v z : ℂ)*F z) (bergman p) := by
    apply iv.norm.mono' (by apply Measurable.aestronglyMeasurable; fun_prop : AEStronglyMeasurable (fun z => (v z : ℂ)*F z) (bergman p))
    filter_upwards [bf] with z hz
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have he := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable (fun z => (g z : ℂ)*shift w z)
      (Measure.map (turn t) (bergman p)) by apply Measurable.aestronglyMeasurable; unfold shift; fun_prop)
  rw [ht.map_eq] at he
  rw [he]
  erw [← integral_sub (aux g hg hi) (aux (g ∘ turn t) (hg.comp ht.measurable) hj)]
  apply norm_integral_le_of_norm_le (hi.sub hj).abs
  filter_upwards [bf] with z hz
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hz

def meanTest (p : ℝ) (g : ℂ → ℝ) (w : ℂ) (η : ℝ) :=
  ∀ t : ℝ, ‖shift w (turn t w) - (∫ z, (g z : ℂ)*shift w (turn t z) ∂bergman p)‖ ≤ η

theorem gap_from_mean (p : ℝ) (g : ℂ → ℝ) (hg : Measurable g)
    (hn : ∫ z, g z ∂bergman p = 1) (h0 : ∀ z, 0 ≤ g z)
    {w : ℂ} (hw : ‖w‖ < 1) {η t : ℝ} (htime : |t| ≤ π)
    (hm : meanTest p g w η) :
    (1/80 : ℝ)*‖w‖^2*min 1 (((1-‖w‖^2)⁻¹)^2*t^2) - η^2/2 ≤ 1-affinity p g t := by
  apply angular_gap p g hg hn h0 hw htime
  have h := hm 0
  simp [turn, shift] at h
  have a := hm t
  have b := test_rotation p g hg hn hw t
  unfold shift at a b ⊢
  have tri (x y z : ℂ) : ‖x‖ ≤ ‖x-y‖ + (‖y-z‖ + ‖z‖) := by
    calc
      _ = ‖(x-y)+((y-z)+z)‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  exact (tri _ _ _).trans ((add_le_add a (add_le_add b h)).trans (by linarith))

theorem correlation_from_means {n : ℕ} {p : ℝ} (hp : 1 < p)
    (q : (Fin n → ℂ) → ℝ) (hq : ∀ x, 0 ≤ q x)
    (f : Fin n → ℂ → ℝ) (mf : ∀ j, Measurable (f j))
    (nf : ∀ j, ∫ z, f j z ∂bergman p = 1) (hf : ∀ j z, 0 ≤ f j z)
    (w : Fin n → ℂ) (η : Fin n → ℝ) (hw : ∀ j, ‖w j‖ < 1) (B : ℝ → ℝ)
    {C L R : ℝ} (hC : 0 ≤ C) (hl : 0 ≤ L)
    (hr : 1 ≤ R) (eq : scale (fun j => ‖w j‖^2) (fun j => (1-‖w j‖^2)⁻¹) (1/R) = (Real.log R)^4)
    (budget : ∑ j, (η j)^2/2 ≤ C*L)
    (hi : IntervalIntegrable (fun s => |B s|/s) volume (1/cutoff R) 1)
    (nq : ∫ x, q x ∂(bergmanLaw n p) = 1)
    (ac : ∀ᵐ x ∂(bergmanLaw n p), 0 < q x → 0 < tensorDensity f x)
    (ik : Integrable (fun x => q x * Real.log (q x / tensorDensity f x)) (bergmanLaw n p))
    (kl : (∫ x, q x * Real.log (q x/tensorDensity f x) ∂(bergmanLaw n p)) ≤ L)
    (hm : ∀ j, meanTest p (f j) (w j) (η j))
    (hz : ∀ s ∈ Set.Ioc (0:ℝ) 1,
      |B s|^2 ≤ ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s) :
    (∫ s in (1/cutoff R)..1, |B s|/s) ≤ 5*(4*(L+C*L+1)/((1/80)*(1/(20*Real.pi))))^(1/4 : ℝ) := by
  apply tensor_correlation hp q hq f mf nf hf (fun j => ‖w j‖^2)
    (fun j => (1-‖w j‖^2)⁻¹) (fun j => (η j)^2/2) B
    (by norm_num : (0:ℝ) < 1/80) hC hl (fun j => sq_nonneg _) _ hr eq budget hi nq ac ik kl _ hz
  · intro j
    exact one_le_inv₀ (by nlinarith [hw j, norm_nonneg (w j)] : 0 < 1-‖w j‖^2) |>.mpr
      (by linarith [sq_nonneg ‖w j‖])
  · intro j t ht
    exact gap_from_mean p (f j) (mf j) (nf j) (hf j) (hw j) (abs_le.mpr ht) (hm j)

#print axioms shift_disk
#print axioms disk_ae
#print axioms test_rotation
#print axioms gap_from_mean
#print axioms correlation_from_means
end Helson

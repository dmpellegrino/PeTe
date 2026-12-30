import PolynomialControl
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_entropy60 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    orbitGain p q ≤ jointDeficit p (orbitMean q) ∧
    jointDeficit p q ≤ marginalLoss p g ∧
    marginalLoss p g = jointDeficit p q +
      ∫ y, q y * log (q y / tensorDensity g y) ∂bergmanLaw n p := by
  intro q g
  have cq := polynomial_cont hk P
  have hq := polynomial_nonneg κ P
  have cg := poly_marginal_cont hp hk P
  have mg := fun j => (cg j).measurable
  have hg := poly_marginal_nonneg p κ P
  have hm : HasMarginals p q g := coord_marginal hp _ cq hq hn
  obtain ⟨hi,he⟩ := ratio_bounded hp hm cq.measurable hq mg hg (joint_bdd hp cq)
    (fun j => disk_bdd hp (cg j))
  have h := ratio_nonneg hp hm cq.measurable hq hn mg hg hi
  refine ⟨sub_le_self _ (disk_joint hp hk hu P hn),?_,?_⟩
  · exact sub_nonneg.mp (he ▸ h)
  · rw [he,add_sub_cancel,marginalLoss]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem ent_barycenter {f : X → ℝ} {v : ℝ} (hv : 0 < v)
    (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (he : Integrable (fun x => ent (f x) v) μ) :
    ent (∫ x, f x ∂μ) v ≤ ∫ x, ent (f x) v ∂μ := by
  let b := ∫ x, f x ∂μ
  rcases (show 0 ≤ b from integral_nonneg hf).eq_or_lt with hz|hb
  · have h := (integral_eq_zero_iff_of_nonneg hf hi).mp hz.symm
    have e : (fun x => ent (f x) v) =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [h] with x hx
      simp [hx,ent]
    change ent b v ≤ _
    rw [integral_congr_ae e,← hz]
    simp [ent]
  have h := (hi.mul_const (log (b*v)+1)).sub (integrable_const b)
  refine le_trans ?_ (integral_mono h he ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub (hi.mul_const _) (integrable_const _),integral_mul_const,integral_const,
      measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    change ent b v ≤ b*(log (b*v)+1)-b
    unfold ent
    exact le_of_eq (by ring)
  intro x
  change f x * (log (b*v)+1) - b ≤ ent (f x) v
  rcases (hf x).eq_or_lt with hx|hx
  · rw [← hx,ent,zero_mul,zero_mul]; linarith
  have ht := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hb hx)) hx.le
  rw [log_div hb.ne' hx.ne',mul_sub (f x) (b/f x),mul_div_cancel₀ _ hx.ne'] at ht
  rw [ent,log_mul hb.ne' hv.ne',log_mul hx.ne' hv.ne']
  linarith

theorem orbit_mixture60 (hp : 1 < p) (q : X → (Fin n → ℂ) → ℝ)
    (hn : ∀ x y, 0 ≤ q x y) (hd : ∀ x, 0 ≤ jointDeficit p (q x))
    (hi : Integrable (fun u : X × (Fin n → ℂ) => orbitMean (q u.1) u.2)
      (μ.prod (bergmanLaw n p)))
    (he : Integrable (fun u : X × (Fin n → ℂ) =>
      ent (orbitMean (q u.1) u.2) (∏ j, diskV p (u.2 j))) (μ.prod (bergmanLaw n p)))
    (hc : Continuous (fun y => ∫ x, orbitMean (q x) y ∂μ))
    (hg : Integrable (fun x => orbitGain p (q x)) μ) :
    (∫ x, orbitGain p (q x) ∂μ) ≤ jointDeficit p (fun y => ∫ x, orbitMean (q x) y ∂μ) := by
  letI := bergman_law_probability n hp
  let E := fun x y => ent (orbitMean (q x) y) (∏ j, diskV p (y j))
  let c := (n:ℝ) * (p/(p-1))
  have hm : Integrable (fun x => jointDeficit p (orbitMean (q x))) μ :=
    he.integral_prod_left.neg.sub (integrable_const c)
  refine (integral_mono hg hm (fun x => sub_le_self _ (hd x))).trans ?_
  change (∫ x, -(∫ y, E x y ∂bergmanLaw n p) - c ∂μ) ≤ -(∫ y, ent (∫ x, orbitMean (q x) y ∂μ) (∏ j, diskV p (y j)) ∂bergmanLaw n p) - c
  have ie : Integrable (fun x => -(∫ y, E x y ∂bergmanLaw n p)) μ := he.integral_prod_left.neg
  rw [integral_sub ie (integrable_const c),integral_neg,
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    integral_integral_swap (f := E) he]
  rw [sub_le_sub_iff_right,neg_le_neg_iff]
  have hn' (x y) := orbit_nonneg (hn x) y
  refine integral_mono_ae (joint_ent_integrable hp hc (fun y => integral_nonneg fun x => hn' x y))
    he.integral_prod_right ?_
  filter_upwards [interior_ae n hp,hi.prod_left_ae,he.prod_left_ae] with y hy h1 h2
  exact ent_barycenter (Finset.prod_pos fun j _ => diskV_pos p (hy j)) (fun x => hn' x y) h1 h2

#print axioms polynomial_entropy60
#print axioms orbit_mixture60
end Helson

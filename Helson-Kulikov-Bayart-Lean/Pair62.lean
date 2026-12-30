import Integrated61
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem mask_support62 (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :
    (∃ T : Finset (Fin n →₀ ℕ), ∀ x, (maskPoly61 S x P).support ⊆ T) ∧
    ∀ a, Continuous (fun x => coeff a (maskPoly61 S x P)) := by
  unfold maskPoly61
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨⟨(C c : MvPolynomial (Fin n) ℂ).support,fun x => by simp⟩,fun a => ?_⟩
    simp only [aeval_C]
    exact continuous_const
  | add P Q hP hQ =>
    obtain ⟨⟨T,ht⟩,hp⟩ := hP
    obtain ⟨⟨U,hu⟩,hq⟩ := hQ
    simp only [map_add,coeff_add]
    refine ⟨⟨T ∪ U,fun x => ?_⟩,fun a => (hp a).add (hq a)⟩
    exact MvPolynomial.support_add.trans (Finset.union_subset_union (ht x) (hu x))
  | mul_X P i hP =>
    obtain ⟨⟨T,ht⟩,hp⟩ := hP
    by_cases h : i ∈ S
    · simp only [map_mul,aeval_X,h,if_true,mul_comm _ (C _)]
      refine ⟨⟨T,fun x a ha => ht x ?_⟩,fun a => ?_⟩
      · rw [MvPolynomial.mem_support_iff,coeff_C_mul] at ha
        exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul ha)
      · simp only [coeff_C_mul]
        exact (continuous_apply i).mul (hp a)
    · simp only [map_mul,aeval_X,h,if_false,support_mul_X]
      refine ⟨⟨T.map (addRightEmbedding (Finsupp.single i 1)),fun x => Finset.map_subset_map.mpr (ht x)⟩,fun a => ?_⟩
      by_cases ha : i ∈ a.support
      · simp only [coeff_mul_X',ha,if_true]
        exact hp _
      · simp only [coeff_mul_X',ha,if_false]
        exact continuous_const

theorem mask_log_cont62 (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :
    Continuous (fun v : (Fin n → ℂ) × (Fin n → ℂ) => eval v.2 (logMultiplier (maskPoly61 S v.1 P))) := by
  obtain ⟨⟨T,ht⟩,hc⟩ := mask_support62 P S
  have he (x y : Fin n → ℂ) : eval y (logMultiplier (maskPoly61 S x P)) =
      ∑ a ∈ T, (Real.log (1+a.degree) : ℂ) * eval y (monomial a (coeff a (maskPoly61 S x P))) := by
    rw [logMultiplier,symbol_eval]
    apply Finset.sum_subset (ht x)
    intro a _ h
    rw [MvPolynomial.mem_support_iff,not_not] at h
    simp [h]
  simp_rw [he,eval_monomial]
  apply continuous_finset_sum
  intro a _
  apply continuous_const.mul
  apply ((hc a).comp continuous_fst).mul
  unfold Finsupp.prod
  fun_prop

theorem pair_product62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) :
    Integrable (fun v : (Fin n → ℂ) × (Fin n → ℂ) =>
      powerDual κ (eval v.2 (maskPoly61 S v.1 P)) *
      eval v.2 (logMultiplier (maskPoly61 S v.1 P)))
      ((bergmanLaw n p).prod (bergmanLaw n p)) := by
  letI := bergman_law_probability n hp
  let F := fun v : (Fin n → ℂ) × (Fin n → ℂ) => eval v.2 (maskPoly61 S v.1 P)
  have cf : Continuous F := by
    unfold F
    simp_rw [mask_eval61]
    exact P.continuous_eval.comp (mask61_cont S)
  have cg := mask_log_cont62 P S
  have cm : Measurable (fun v => powerDual κ (F v)) := by
    unfold powerDual
    apply Complex.continuous_conj.measurable.comp
    have mf := cf.measurable
    fun_prop
  let K := Metric.closedBall (0 : Fin n → ℂ) 1
  have hc := (cf.norm.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ κ-1))).mul cg.norm
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Fin n → ℂ) 1).prod
    (isCompact_closedBall (0 : Fin n → ℂ) 1)).bddAbove_image hc.continuousOn
  have ha : ∀ᵐ x ∂bergmanLaw n p, x ∈ K := by
    filter_upwards [interior_ae n hp] with x hx
    unfold K
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (hx i).le
  apply (integrable_const C).mono' (cm.mul cg.measurable).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
    Measure.quasiMeasurePreserving_snd.ae ha] with v hx hy
  rw [norm_mul,powerDual_norm hk]
  exact hC ⟨v,⟨hx,hy⟩,rfl⟩

theorem pair_int62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) : Integrable (sectionPair61 p κ P S) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  exact (pair_product62 hp hk P S).integral_prod_left.re

#print axioms pair_int62
end Helson

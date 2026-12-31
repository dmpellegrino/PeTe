import RosWeightedSampleHomogeneous
import RosWeightedSampleBudget
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {J n : ℕ} {l : Fin J → ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem listed_embedding (hp : 2 < p.toReal) (w : Fin n → ℝ) (beta : ℝ) (hbeta : 0 < beta)
    (phaseOK : K → Prop) (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (J : ℕ) (l : Fin J → ℕ) (B : ℝ), 1 ≤ B →
        (∀ j, ∃ e : ℕ, l j = 2^e) → Antitone l →
        (∑ j, (l j:ℝ)^(1/(p.toReal-1))) ≤ B →
        ∀ G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K),
        (∀ x, listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2) →
        (∀ x, X p w x ≤ 1 → listMoment p.toReal (G x) ≤ c) →
        ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ 2*(B/c)^(p.toReal-1) ∧
          Fits p (K:=K) w (((2+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) ∧
          FitsY p (K:=K) w (((1+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) := by
  obtain ⟨c,hc,hc1,h⟩ := hsampling δ hδ hδ1
  refine ⟨c,hc,hc1,?_⟩
  intro J l B hB hl hmono hcost G hV hP
  obtain ⟨M,hM,hd,hm,hMB⟩ := choose_sample_size hp hB hc hc1 l hl hcost
  have hlpos (j : Fin J) : 0 < l j := by obtain ⟨e,he⟩ := hl j; rw [he]; positivity
  obtain ⟨A,hphase,hA⟩ := h J M l hM hlpos hd hmono hm
  have hunit (x : Fin n → K) (hx : X p w x ≤ 1) :
      |sampleMoment p.toReal A (G x)-beta*(listMoment 2 (G x))^(p.toReal/2)| ≤ δ := by
    apply hA
    · rw [hV]
      have hh : Real.sqrt (∑ i, (w i*‖x i‖)^2) ≤ 1 := (le_max_right _ _).trans hx
      have he := Real.sq_sqrt (show 0 ≤ ∑ i, (w i*‖x i‖)^2 by exact sum_nonneg fun i _ => sq_nonneg _)
      nlinarith [Real.sqrt_nonneg (∑ i, (w i*‖x i‖)^2)]
    · exact hP x hx
  have herr := sample_homogeneous_error p hp w A G beta δ hδ.le hunit
  obtain ⟨S,hS⟩ := sample_scaled_linear p hp hM beta hbeta A G
  have herror (x : Fin n → K) :
      |RosComplex.lp p (S x)^p.toReal-(∑ i, (w i*‖x i‖)^2)^(p.toReal/2)| ≤
        (δ/beta)*(X p w x)^p.toReal := by
    rw [hS,← hV]
    have he : sampleMoment p.toReal A (G x)/beta-listMoment 2 (G x)^(p.toReal/2) =
      (sampleMoment p.toReal A (G x)-beta*listMoment 2 (G x)^(p.toReal/2))/beta := by field_simp
    rw [he,abs_div,abs_of_pos hbeta]
    exact (div_le_div_of_nonneg_right (herr x) hbeta.le).trans_eq (by ring)
  exact ⟨M,hM,hMB,sampling_to_embedding p hp w S (div_nonneg hδ.le hbeta.le) hδβ herror⟩

#print axioms listed_embedding
end
end RosWeighted

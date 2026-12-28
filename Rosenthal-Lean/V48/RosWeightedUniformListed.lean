import RosWeightedHeadTailLists
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
theorem uniform_listed_embedding (hp : 2 < p.toReal) (beta : ℝ) (hbeta : 0 < beta)
    (phaseOK : K → Prop) (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (J : ℕ) (l : Fin J → ℕ) (B : ℝ), 1 ≤ B →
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
  intro n w J l B hB hl hmono hcost G hV hP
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


theorem uniform_listed_embedding_repeated (hp : 2 < p.toReal) (beta : ℝ) (hbeta : 0 < beta)
    (phaseOK : K → Prop) (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (n : ℕ) (w : Fin n → ℝ) (J : ℕ) (l : Fin J → ℕ) (B : ℝ), 1 ≤ B →
        (∀ j, ∃ e : ℕ, l j = 2^e) →
        (∑ j, (l j:ℝ)^(1/(p.toReal-1))) ≤ B →
        ∀ G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K),
        (∀ x, listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2) →
        (∀ x, X p w x ≤ 1 → listMoment p.toReal (G x) ≤ C) →
        ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ D*B^(p.toReal-1) ∧
          Fits p (K:=K) w (((2+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) ∧
          FitsY p (K:=K) w (((1+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) := by
  obtain ⟨c,hc,hc1,hemb⟩ := uniform_listed_embedding p hp beta hbeta phaseOK hsampling δ hδ hδ1 hδβ
  obtain ⟨L,hL,hLC⟩ := choose_repetition hp hC hc
  let D := 2*((L:ℝ)/c)^(p.toReal-1)
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro n w J l B hB hl hcost G hV hP
  obtain ⟨J',l',hmono,hll,hbudget,G',hV',hP'⟩ := repeated_list_map p.toReal L hL G
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨M,hM,hMbound,hX,hY⟩ := hemb n w J' l' ((L:ℝ)*B) (by nlinarith)
    (fun j' => by obtain ⟨j,hj⟩ := hll j'; rw [hj]; exact hl j)
    hmono (by rw [hbudget]; exact mul_le_mul_of_nonneg_left hcost hLr.le) G'
    (fun x => (hV' x).trans (hV x))
    (fun x hx => by rw [hP']; exact (mul_le_mul_of_nonneg_left (hP x hx) (Real.rpow_nonneg hLr.le _)).trans hLC)
  refine ⟨M,hM,?_,hX,hY⟩
  apply hMbound.trans_eq
  unfold D
  rw [show (L:ℝ)*B/c = ((L:ℝ)/c)*B by ring,Real.mul_rpow (div_nonneg hLr.le hc.le) (by linarith : 0 ≤ B)]
  ring


#print axioms uniform_listed_embedding
#print axioms uniform_listed_embedding_repeated
end
end RosWeighted

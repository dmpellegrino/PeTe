import RosWeightedListRepeatConcrete
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K] {n : ℕ}
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem listed_embedding_repeated (hp : 2 < p.toReal) (w : Fin n → ℝ) (beta : ℝ) (hbeta : 0 < beta)
    (phaseOK : K → Prop) (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (J : ℕ) (l : Fin J → ℕ) (B : ℝ), 1 ≤ B →
        (∀ j, ∃ e : ℕ, l j = 2^e) →
        (∑ j, (l j:ℝ)^(1/(p.toReal-1))) ≤ B →
        ∀ G : (Fin n → K) →ₗ[K] ((j : Fin J) → Fin (l j) → K),
        (∀ x, listMoment 2 (G x) = ∑ i, (w i*‖x i‖)^2) →
        (∀ x, X p w x ≤ 1 → listMoment p.toReal (G x) ≤ C) →
        ∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ D*B^(p.toReal-1) ∧
          Fits p (K:=K) w (((2+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) ∧
          FitsY p (K:=K) w (((1+δ/beta)/(1-δ/beta))^(1/p.toReal)) (n+M) := by
  obtain ⟨c,hc,hc1,hemb⟩ := listed_embedding p hp w beta hbeta phaseOK hsampling δ hδ hδ1 hδβ
  obtain ⟨L,hL,hLC⟩ := choose_repetition hp hC hc
  let D := 2*((L:ℝ)/c)^(p.toReal-1)
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro J l B hB hl hcost G hV hP
  obtain ⟨J',l',hmono,hll,hbudget,G',hV',hP'⟩ := repeated_list_map p.toReal L hL G
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨M,hM,hMbound,hX,hY⟩ := hemb J' l' ((L:ℝ)*B) (by nlinarith)
    (fun j' => by obtain ⟨j,hj⟩ := hll j'; rw [hj]; exact hl j)
    hmono (by rw [hbudget]; exact mul_le_mul_of_nonneg_left hcost hLr.le) G'
    (fun x => (hV' x).trans (hV x))
    (fun x hx => by rw [hP']; exact (mul_le_mul_of_nonneg_left (hP x hx) (Real.rpow_nonneg hLr.le _)).trans hLC)
  refine ⟨M,hM,?_,hX,hY⟩
  apply hMbound.trans_eq
  unfold D
  rw [show (L:ℝ)*B/c = ((L:ℝ)/c)*B by ring,Real.mul_rpow (div_nonneg hLr.le hc.le) (by linarith : 0 ≤ B)]
  ring

#print axioms listed_embedding_repeated
end
end RosWeighted

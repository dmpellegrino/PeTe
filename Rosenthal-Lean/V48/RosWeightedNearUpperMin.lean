import RosWeightedNearUpper
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

theorem F_attained (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} (w : Fin n → ℝ) (d : ℝ) :
    ∃ k : Fin (n+1), F p w d = (n:ℝ)+costAt p w d k := by
  obtain ⟨k,hk,hmin⟩ := exists_min_image (univ : Finset (Fin (n+1))) (costAt p w d) univ_nonempty
  have hm (j : Fin (n+1)) : costAt p w d k ≤ costAt p w d j := hmin j (mem_univ j)
  have hb : BddBelow (Set.range (costAt p w d)) := ⟨_, by rintro _ ⟨j,rfl⟩; exact hm j⟩
  refine ⟨k,?_⟩
  unfold F
  congr 1
  exact le_antisymm (csInf_le hb (Set.mem_range_self k)) (le_csInf (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact hm j))

theorem near_upper_min (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (beta : ℝ) (hbeta : 0 < beta) (phaseOK : K → Prop)
    (hsampling : SamplingApproximation p.toReal beta phaseOK)
    (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hframe : EuclideanFrame p.toReal K A C)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hδβ : δ/beta < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (hn : 0 < n) (w : Fin n → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∃ N : ℕ, (N:ℝ) ≤ D*F p w 1 ∧
        Fits p (K:=K) w (((2+δ/beta)/(1-δ/beta))^(1/p.toReal)) N ∧
        FitsY p (K:=K) w (((1+δ/beta)/(1-δ/beta))^(1/p.toReal)) N := by
  obtain ⟨D,hD,h⟩ := near_upper_at_cutoff p hp beta hbeta phaseOK hsampling A C hA hC hframe δ hδ hδ1 hδβ
  refine ⟨D,hD,?_⟩
  intro n hn w hw hw1
  obtain ⟨k,hk⟩ := F_attained p w 1
  rw [hk]
  exact h n hn w hw hw1 k

#print axioms F_attained
#print axioms near_upper_min
end
end RosWeighted

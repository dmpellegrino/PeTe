import RosWeightedMinTheoremA
import RosWeightedCostScale
import RosIndependentTransferCore
import RosIndependentSpan
import RosWeightedSampleLinear

open scoped ENNReal

namespace RosWeighted
noncomputable section

/-- Embedding predicate for a normed space over either scalar field. -/
def IndependentSpaceFits (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Type) (E : Type*)
    [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] (D : ℝ) (N : ℕ) : Prop :=
  RosIndependentTransferCore.ScaledFits (K:=K) (fun x : E => ‖x‖)
    (fun _ x => RosComplex.lp p x) D N

/-- Normalized norm comparison for the weighted space. This is the
input of Rosenthal's classical inequality, with the coefficient map scaled
by a common positive factor. It is an assumption, not a declared axiom. -/
def IndependentXModel (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Type) (E : Type*)
    [RCLike K] [NormedAddCommGroup E] [NormedSpace K E] {n : ℕ}
    (w : Fin n → ℝ) (L : ℝ) : Prop :=
  ∃ U : (Fin n → K) ≃ₗ[K] E, ∀ x, X p w x ≤ ‖U x‖ ∧ ‖U x‖ ≤ L * X p w x

/-- The independent-variable corollary for a single field, using the
classical norm comparison and the two estimates on X. -/
theorem independent_minimum_of_model (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 2 < p.toReal) (K : Type) [RCLike K]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace K E] {n : ℕ}
    (w : Fin n → ℝ) (L c B : ℝ) (hL : 1 ≤ L) (hc : 0 < c) (hB : 0 < B)
    (hw : ∀ i, 0 ≤ w i) (hmodel : IndependentXModel p K E w L)
    (hl : ∀ D ≥ 1, ∀ N : ℕ, Fits p (K:=K) w D N → c*F p w D ≤ (N:ℝ))
    (hu : ∀ D ≥ (2:ℝ)^(1/p.toReal)+1,
      ∃ N : ℕ, (N:ℝ) ≤ B*F p w D ∧ Fits p (K:=K) w D N) :
    ∀ D ≥ L*((2:ℝ)^(1/p.toReal)+1),
      MinBound (IndependentSpaceFits p K E D)
        ((c/L^(2*p.toReal))*F p w D) ((B*L^(2*p.toReal))*F p w D) := by
  obtain ⟨U,hU⟩ := hmodel
  have hC : 0 < L^(2*p.toReal) := Real.rpow_pos_of_pos (by linarith) _
  have hd₀ : 1 ≤ (2:ℝ)^(1/p.toReal)+1 :=
    le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
  have hs := RosIndependentTransferCore.cost_bounds
      (X p (K:=K) w) (fun x : E => ‖x‖) (fun _ x => RosComplex.lp p x)
      U L (L^(2*p.toReal)) ((2:ℝ)^(1/p.toReal)+1) c B hL hC hd₀ hc hB hU
      (F p w) (fun d hd => F_scale p hp w hw d L hd hL) hl
      (fun d hd => by
        obtain ⟨N,hN,hfit⟩ := hu d hd
        exact ⟨N,hfit,hN⟩)
  intro D hD
  have hD' : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hL hd₀).trans hD
  apply minBound_of_bounds
  · exact hs.1 D hD'
  · obtain ⟨N,hfit,hN⟩ := hs.2 D hD
    exact ⟨N,hN,hfit⟩

/-- Corollary 6.2, for both scalar fields. The constants are uniform in the
dimension and weights for a given norm-comparison constant L. The sole
additional classical input is IndependentXModel (Rosenthal's inequality). -/
theorem RosenthalRevised29_independent_conditional
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal) (L : ℝ) (hL : 1 ≤ L) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (n : ℕ), 0 < n →
      ∀ (w : Fin n → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Antitone w →
      (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E],
        IndependentXModel p ℝ E w L → ∀ D ≥ L*((2:ℝ)^(1/p.toReal)+1),
          MinBound (IndependentSpaceFits p ℝ E D) (a*F p w D) (b*F p w D)) ∧
      (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E],
        IndependentXModel p ℂ E w L → ∀ D ≥ L*((2:ℝ)^(1/p.toReal)+1),
          MinBound (IndependentSpaceFits p ℂ E D) (a*F p w D) (b*F p w D)) := by
  obtain ⟨⟨c,hc,hlo⟩,hup⟩ := RosenthalV48TheoremA p hp
  obtain ⟨B,hB,hup⟩ := hup 1 (by norm_num)
  have hC : 0 < L^(2*p.toReal) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨c/L^(2*p.toReal),B*L^(2*p.toReal),div_pos hc hC,mul_pos hB hC,?_⟩
  intro n hn w hw hw1 hm
  obtain ⟨hX,_⟩ := hup n hn w hw hw1 hm
  constructor
  · intro E instN instS hmodel
    exact independent_minimum_of_model p hp ℝ E w L c B hL hc hB hw hmodel
      (fun D hD N hfit => hlo n N w D hn hD hw hw1 hm (Or.inl hfit))
      (fun D hD => (hX D hD).1)
  · intro E instN instS hmodel
    exact independent_minimum_of_model p hp ℂ E w L c B hL hc hB hw hmodel
      (fun D hD N hfit => hlo n N w D hn hD hw hw1 hm (Or.inr (Or.inl hfit)))
      (fun D hD => (hX D hD).2)

#print axioms independent_minimum_of_model
#print axioms RosenthalRevised29_independent_conditional

/-- The abstract model is obtained from the actual span directly, once the
two-sided estimate on finite linear combinations of the family is supplied. -/
theorem independent_model_of_norm_comparison
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Type) (E : Type*) [RCLike K]
    [NormedAddCommGroup E] [NormedSpace K E] {n : ℕ}
    (f : Fin n → E) (w : Fin n → ℝ) (L a : ℝ) (ha : 0 < a)
    (h : ∀ x : Fin n → K, a*X p w x ≤ ‖∑ i, x i • f i‖ ∧
      ‖∑ i, x i • f i‖ ≤ a*L*X p w x) :
    IndependentXModel p K (Submodule.span K (Set.range f)) w L :=
  RosIndependentTransferCore.normalized_span_equivalence f (X p w) a L ha
    (fun x hx => X_eq_zero p w x (le_antisymm hx (X_nonneg p w x))) h

#print axioms independent_model_of_norm_comparison

end
end RosWeighted

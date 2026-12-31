import RosWeightedTarget
import RosIndependentSpan
import RosIndependentCostCore

open scoped ENNReal BigOperators
namespace RosWeighted
open RosIndependentTransferCore
noncomputable section

/-- The checkpoint's cost is definitionally identical to the independently
replayed cost used in the scaling certificate. -/
theorem independent_F_scale (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (d L : ℝ) (hd : 0 < d) (hL : 1 ≤ L) :
    F p w d ≤ L^(2*p.toReal)*F p w (L*d) :=
  RosIndependentCostCore.F_scale p hp w hw d L hd hL

theorem independent_X_eq_zero_of_nonpos (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {n : ℕ} {K : Type} [RCLike K] (w : Fin n → ℝ) (x : Fin n → K)
    (h : X p w x ≤ 0) : x = 0 := by
  have hn : RosComplex.lp p x = 0 :=
    le_antisymm ((le_max_left _ _).trans h) (norm_nonneg _)
  unfold RosComplex.lp at hn
  apply (WithLp.equiv p (Fin n → K)).symm.injective
  exact norm_eq_zero.mp hn

/-- Corollary 6.2's reduction to the two established bounds of Theorem A and
the classical Rosenthal inequality for linear combinations. Uses the actual
checkpoint predicates and cost, not a new weighted-space model. -/
theorem independent_corollary_of_estimates
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 < p.toReal)
    (K : Type) (E : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    {n : ℕ} (f : Fin n → E) (w : Fin n → ℝ)
    (L a c B : ℝ) (hL : 1 ≤ L) (ha : 0 < a) (hc : 0 < c) (hB : 0 < B)
    (hw : ∀ i, 0 ≤ w i)
    (hRos : ∀ x : Fin n → K, a*X p w x ≤ ‖∑ i, x i • f i‖ ∧
      ‖∑ i, x i • f i‖ ≤ a*L*X p w x)
    (hl : ∀ D ≥ 1, ∀ N : ℕ, Fits p (K:=K) w D N → c*F p w D ≤ (N:ℝ))
    (hu : ∀ D ≥ (2:ℝ)^(1/p.toReal)+1, ∃ N : ℕ,
      Fits p (K:=K) w D N ∧ (N:ℝ) ≤ B*F p w D) :
    ∀ D ≥ L*((2:ℝ)^(1/p.toReal)+1), ∃ N : ℕ,
      ScaledFits (K:=K) (fun x : Submodule.span K (Set.range f) => ‖x‖)
        (fun _ x => RosComplex.lp p x) D N ∧
      (∀ M : ℕ, ScaledFits (K:=K) (fun x : Submodule.span K (Set.range f) => ‖x‖)
        (fun _ x => RosComplex.lp p x) D M → N ≤ M) ∧
      (c/L^(2*p.toReal))*F p w D ≤ (N:ℝ) ∧
      (N:ℝ) ≤ (B*L^(2*p.toReal))*F p w D := by
  obtain ⟨U,hU⟩ := normalized_span_equivalence f (X p w) a L ha
    (independent_X_eq_zero_of_nonpos p w) hRos
  have hC : 0 < L^(2*p.toReal) := Real.rpow_pos_of_pos (by linarith) _
  have hd₀ : 1 ≤ (2:ℝ)^(1/p.toReal)+1 :=
    le_add_of_nonneg_left (Real.rpow_nonneg (by norm_num) _)
  have hs := cost_bounds (X p (K:=K) w)
      (fun x : Submodule.span K (Set.range f) => ‖x‖)
      (fun _ x => RosComplex.lp p x) U L (L^(2*p.toReal)) ((2:ℝ)^(1/p.toReal)+1)
      c B hL hC hd₀ hc hB hU (F p w)
      (fun d hd => independent_F_scale p hp w hw d L hd hL) hl hu
  intro D hD
  exact least_dimension_bounds _ _ _
    (hs.1 D ((one_le_mul_of_one_le_of_one_le hL hd₀).trans hD)) (hs.2 D hD)

#print axioms independent_F_scale
#print axioms independent_X_eq_zero_of_nonpos
#print axioms independent_corollary_of_estimates
end
end RosWeighted

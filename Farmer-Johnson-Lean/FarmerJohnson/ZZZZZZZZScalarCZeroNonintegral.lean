import FarmerJohnson.CZeroCounterexample
import FarmerJohnson.ZZZZZZZIntegralLipZero

/-! The article's nonintegrality obstruction on a literal compact countable
subset of scalar c₀, with the actual ℓ₂ graph target and canonical
evaluation factorization through Lip₀(Y)*. -/
open scoped BigOperators ENNReal NNReal
open MeasureTheory NormedSpace
namespace FarmerJohnson.IntegralBlock
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- A finite summing norm implies the corresponding Lipschitz estimate,
using a one-pair test. -/
theorem summing_one_lipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (T : X → Y) (C : ℝ≥0) (hT : Summing.piLExtended T 1 ≤ ENNReal.ofReal C) :
    LipschitzWith C T := by
  have h := (Summing.piLExtended_le_iff_admissible T 1 (C:ℝ) (by norm_num) C.coe_nonneg).mp hT
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u : Fin 1 → X := fun _ => x
  let v : Fin 1 → X := fun _ => y
  let w : Fin 1 → ℝ := fun _ => 1
  have hu : ∀ i, 0 ≤ w i := fun _ => zero_le_one
  have h1 := h 1 u v w hu
  have hD : sSup (Summing.scalarValues u v w 1 (fun r => Real.rpow r (1/1))) ≤ dist x y := by
    apply csSup_le
    · exact ⟨_,⟨⟨fun _ => (0:ℝ),Summing.constant_scalar_lipschitz 0⟩,rfl⟩⟩
    · rintro _ ⟨g,rfl⟩
      have hg := g.property.dist_le_mul x y
      simpa [Summing.poweredScalarSum,u,v,w,Real.dist_eq] using hg
  have hh : dist (T x) (T y) ≤ (C:ℝ) * sSup
      (Summing.scalarValues u v w 1 (fun r => Real.rpow r (1/1))) := by
    simpa [Summing.poweredNumerator,u,v,w] using h1
  exact hh.trans (mul_le_mul_of_nonneg_left hD C.coe_nonneg)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- No canonical evaluation factorization is possible for a map from the
countable scalar c₀ example with no extension. The contraction used to
return from Lip₀(Y)* to Y was proved, not assumed. -/
theorem scalarCZero_no_LipZero_factorization (s : ObsNets)
    (R : Set ScalarCZero) (T : R → lp (ObsTarget s) 2) (hc : R.Countable)
    (hs : ¬ ∃ F : ScalarCZero → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
      LipschitzWith L F ∧ ∀ a : R, F a = T a)
    (q : ENNReal) [Fact (1 ≤ q)] :
    ¬ ∃ (A : R → Lp ℝ ∞ μ)
      (B : Lp ℝ q μ → Dual ℝ (LipZero.Lip0Space (lp (ObsTarget s) 2))) (K L : ℝ≥0),
      LipschitzWith K A ∧ LipschitzWith L B ∧
      ∀ x, B (linfToLp μ q (A x)) = LipZero.evaluation _ (T x) := by
  classical
  letI : Countable R := hc.to_subtype
  have hnonempty : Nonempty R := by
    by_contra h
    letI : IsEmpty R := not_nonempty_iff.mp h
    apply hs
    refine ⟨fun _ => 0,0,LipschitzWith.of_dist_le_mul (fun _ _ => by simp),fun x => isEmptyElim x⟩
  letI : Nonempty R := hnonempty
  rintro ⟨A,B,K,L,hA,hB,he⟩
  let P := LipZero.sumEvaluationRetraction (ObsTarget s)
  have hP : LipschitzWith 1 P := LipZero.sumEvaluationRetraction_lipschitz (ObsTarget s)
  apply no_LInf_factorization_of_no_extension (μ:=μ) R T hs
  refine ⟨A,P ∘ B ∘ linfToLp μ q,K,L,hA,?_,?_⟩
  · simpa using hP.comp (hB.comp (linfToLp_contraction μ q))
  · intro x
    change P (B (linfToLp μ q (A x))) = T x
    rw [he x]
    exact LipZero.sumEvaluationRetraction_left_inverse (ObsTarget s) (T x)

universe u

/-- Literal scalar c₀ domain, summing constant at most 16, cotype-two
constant at most 6, no Lipschitz extension and no Lipschitz q-integral
factorization in the canonical Lip₀ dual, for every q≥1. -/
theorem exists_scalar_cZero_nonintegral :
    ∃ s : ObsNets, ∃ R : Set ScalarCZero, ∃ T : R → lp (ObsTarget s) 2,
      IsCompact R ∧ R.Countable ∧ LipschitzWith 16 T ∧
      Summing.piLExtended T 1 ≤ ENNReal.ofReal 16 ∧
      (∀ (n : ℕ) (x : Fin n → lp (ObsTarget s) 2),
        ∑ i, ‖x i‖^2 ≤ 36 * (((2:ℝ)^n)⁻¹ *
          ∑ r : Fin n → Bool, ‖∑ i, Rademacher.sign (r i) • x i‖^2)) ∧
      (¬ ∃ G : ScalarCZero → lp (ObsTarget s) 2, ∃ L : ℝ≥0,
        LipschitzWith L G ∧ ∀ x : R, G x = T x) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : ENNReal) [Fact (1 ≤ q)],
        ¬ ∃ (A : R → Lp ℝ ∞ μ)
          (B : Lp ℝ q μ → Dual ℝ (LipZero.Lip0Space (lp (ObsTarget s) 2))) (K L : ℝ≥0),
          LipschitzWith K A ∧ LipschitzWith L B ∧
          ∀ x, B (linfToLp μ q (A x)) = LipZero.evaluation _ (T x) := by
  obtain ⟨s,R,T,hcompact,hcount,hsum,hcotype,hbad⟩ := exists_scalar_cZero_graph_obstruction
  have hLip : LipschitzWith 16 T := summing_one_lipschitz T 16 (by simpa using hsum)
  exact ⟨s,R,T,hcompact,hcount,hLip,hsum,hcotype,hbad,fun Ω _ μ _ q _ =>
    scalarCZero_no_LipZero_factorization μ s R T hcount hbad q⟩

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.summing_one_lipschitz
#print axioms FarmerJohnson.IntegralBlock.scalarCZero_no_LipZero_factorization
#print axioms FarmerJohnson.IntegralBlock.exists_scalar_cZero_nonintegral

import FarmerJohnson.ParityTestingRecovery

/-! Global exact testing by finite subsets of finite-dimensional ℓ₁.
The domain and codomain are arbitrary metric spaces; finite label orders
are auxiliary and need not be compatible with their metrics. -/
open scoped ENNReal BigOperators
namespace FarmerJohnson.Summing
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [PseudoMetricSpace Y]

/-- A common admissible constant for all finite-dimensional ℓ₁ tests
is an admissible constant on the entire metric domain. -/
theorem global_admissible_of_finite_l1 (T : X → Y) (p C : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (h : ∀ (ι : Type u) [Fintype ι] (s : Set (PiLp 1 (fun _ : ι => ℝ))),
      s.Finite → ∀ (F : s → X), LipschitzWith 1 F → Admissible (T ∘ F) p C) :
    Admissible T p C := by
  classical
  apply (admissible_iff_finite_subsets T p C).mpr
  intro s hs
  letI : Finite s := hs.to_subtype
  letI : Fintype s := Fintype.ofFinite s
  letI : LinearOrder s := LinearOrder.lift' (Fintype.equivFin s) (Fintype.equivFin s).injective
  by_cases hne : s.Nonempty
  · obtain ⟨x,hx⟩ := hne
    apply ParityFibers.finite_l1_admissible_recovery (⟨x,hx⟩ : s) (fun t : s => T t.val) p C hp hC
    intro ι _ A hA F hF
    have hIncl : LipschitzWith 1 (Subtype.val : s → X) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      simp [Subtype.dist_eq]
    exact h ι A hA (Subtype.val ∘ F) (by simpa using hIncl.comp hF)
  · intro k a b w hw
    by_cases hk : k = 0
    · subst k
      change (∑ i : Fin 0, w i * Real.rpow (dist (T (a i).val) (T (b i).val)) p)^(1/p) ≤
        C*ordinaryDenominator a b w p
      have hp0 : 0 < p := by linarith
      rw [Finset.sum_of_isEmpty, Real.zero_rpow (by positivity : 1/p ≠ 0)]
      exact mul_nonneg hC (ordinaryDenominator_nonneg a b w hw p hp0)
    · exact (hne ⟨(a ⟨0,Nat.pos_of_ne_zero hk⟩).val,(a ⟨0,Nat.pos_of_ne_zero hk⟩).property⟩).elim

/-- The universe-polymorphic index type records the finite coordinate
set, an actual finite subset, and a contraction into the source. -/
def FiniteL1Tests (X : Type u) [MetricSpace X] :=
  Σ (ι : Type u), Σ (ft : Fintype ι),
    letI := ft
    Σ (s : Set (PiLp 1 (fun _ : ι => ℝ))), {F : s → X // s.Finite ∧ LipschitzWith 1 F}

def finiteL1TestValue (T : X → Y) (p : ℝ) (t : FiniteL1Tests X) : ENNReal := by
  rcases t with ⟨ι,ft,s,F,hF⟩
  letI := ft
  exact piLExtended (T ∘ F) p

/-- Exact extended-real equality, including nonsumming maps. Every
finite-dimensional ℓ₁ test is represented with its true scalar supremum. -/
theorem piLExtended_eq_finite_l1_tests (T : X → Y) (p : ℝ) (hp : 1 ≤ p) :
    piLExtended T p = ⨆ t : FiniteL1Tests X, finiteL1TestValue T p t := by
  let K := ⨆ t : FiniteL1Tests X, finiteL1TestValue T p t
  change piLExtended T p = K
  have hp0 : 0 < p := by linarith
  apply le_antisymm
  · by_cases hK : K = ⊤
    · rw [hK]; exact le_top
    · have hc : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK
      rw [← hc]
      apply piLExtended_le_of_admissible _ _ _ ENNReal.toReal_nonneg
      apply global_admissible_of_finite_l1 T p K.toReal hp ENNReal.toReal_nonneg
      intro ι ft s hs F hF
      apply (piLExtended_le_iff_admissible _ p K.toReal hp0 ENNReal.toReal_nonneg).mp
      rw [hc]
      exact le_iSup (finiteL1TestValue T p) ⟨ι,ft,s,F,hs,hF⟩
  · apply iSup_le
    intro t
    rcases t with ⟨ι,ft,s,F,hF⟩
    letI := ft
    exact piLExtended_precompose T F hF.2 p hp0

end
end FarmerJohnson.Summing
#print axioms FarmerJohnson.Summing.global_admissible_of_finite_l1
#print axioms FarmerJohnson.Summing.piLExtended_eq_finite_l1_tests

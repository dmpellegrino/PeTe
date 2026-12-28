import FarmerJohnson.CKFiberTest

/-! Remove the two graph approximation errors and recover the exact
extended-real summing norm from whole finite-dimensional sup-norm
contractions, conditional solely on the graph test packages. -/
open scoped BigOperators NNReal ENNReal
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

theorem graph_test_error_remove (A K B C W : ℝ)
    (h : ∀ η δ : ℝ, 0 < η → 0 < δ → A ≤ K*(1+2*η)*(B+2*(C*δ)*W)) :
    A ≤ K*B := by
  have hz : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hlim : Tendsto (fun n : ℕ => K*(1+2*(n:ℝ)⁻¹)*(B+2*(C*(n:ℝ)⁻¹)*W))
      atTop (𝓝 (K*B)) := by
    simpa only [mul_zero,zero_mul,add_zero,mul_one] using
      ((((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add (hz.const_mul 2)).const_mul K).mul
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => B) atTop (𝓝 B)).add (((hz.const_mul C).const_mul 2).mul_const W)))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  exact h _ _ (inv_pos.mpr hpos) (inv_pos.mpr hpos)

variable {X Y : Type*} [NormedAddCommGroup X] [PseudoMetricSpace Y]

/-- A nontrivial finite pointed subset admits the graph test construction
for arbitrarily small parameters. The expansion factor may depend on
the subset, but not on either approximation parameter. -/
def FiberSupTestAvailable (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ s : Set X, s.Finite → (0:X) ∈ s → (∃ x ∈ s, x ≠ 0) →
    ∃ q : ℝ, 1 < q ∧ ∀ η δ : ℝ, 0 < η → 0 < δ →
      Nonempty (FiberSupTest (fun x : s => x.val) (1+2*η) δ q)

def pointedSupNormTestSup (T : X → Y) (p : ℝ) : ENNReal :=
  ⨆ n : {n : ℕ // 0 < n}, ⨆ F : {F : (Fin n.val → ℝ) → X // LipschitzWith 1 F ∧ F 0 = 0},
    Summing.piLExtended (T ∘ F.val) p

def finiteSupNormTestSup (T : X → Y) (p : ℝ) : ENNReal :=
  ⨆ n : {n : ℕ // 0 < n}, ⨆ F : {F : (Fin n.val → ℝ) → X // LipschitzWith 1 F},
    Summing.piLExtended (T ∘ F.val) p

theorem finiteSupNormTestSup_le (T : X → Y) (p : ℝ) (hp : 0 < p) :
    finiteSupNormTestSup T p ≤ Summing.piLExtended T p := by
  apply iSup_le
  intro n
  apply iSup_le
  intro F
  exact Summing.piLExtended_precompose T F.val F.property p hp

theorem pointedSupNormTestSup_le (T : X → Y) (p : ℝ) :
    pointedSupNormTestSup T p ≤ finiteSupNormTestSup T p := by
  apply iSup_le
  intro n
  apply iSup_le
  intro F
  exact (le_iSup (fun H : {H : (Fin n.val → ℝ) → X // LipschitzWith 1 H} =>
      Summing.piLExtended (T ∘ H.val) p) ⟨F.val,F.property.1⟩).trans
    (le_iSup (fun n : {n : ℕ // 0 < n} =>
      ⨆ H : {H : (Fin n.val → ℝ) → X // LipschitzWith 1 H},
        Summing.piLExtended (T ∘ H.val) p) n)

set_option maxHeartbeats 1500000 in
theorem admissible_of_fiber_sup_tests (T : X → Y) (p K : ℝ) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hpackages : FiberSupTestAvailable X)
    (htest : ∀ n : ℕ, 0 < n → ∀ F : (Fin n → ℝ) → X, LipschitzWith 1 F →
      F 0 = 0 → Summing.Admissible (T ∘ F) p K) :
    Summing.Admissible T p K := by
  intro k u v a ha
  let s : Set X := Set.range u ∪ Set.range v ∪ {0}
  have hs : s.Finite := ((Set.finite_range u).union (Set.finite_range v)).union (Set.finite_singleton 0)
  have hz : (0:X) ∈ s := Or.inr rfl
  let u' : Fin k → s := fun i => ⟨u i, Or.inl (Or.inl ⟨i,rfl⟩)⟩
  let v' : Fin k → s := fun i => ⟨v i, Or.inl (Or.inr ⟨i,rfl⟩)⟩
  have hp' : 0 < p := by linarith
  change Real.rpow (Summing.poweredNumerator T u v a p) (1/p) ≤
    K * Summing.ordinaryDenominator u v a p
  by_cases hn : ∃ x ∈ s, x ≠ 0
  · obtain ⟨q,hq,hP⟩ := hpackages s hs hz hn
    apply graph_test_error_remove _ _ _ (fiberErrorConstant p q) ((∑ i, a i)^(1/p))
    intro η δ hη hδ
    obtain ⟨P⟩ := hP η δ hη hδ
    have H := fiber_test_admissible_bound P T (by linarith) hδ hq u' v' a ha p K hp hK
      (htest P.n P.npos P.F P.FLip P.Fzero)
    rw [Summing.ordinaryDenominator_subtype] at H
    exact H
  · have hzero : ∀ x ∈ s, x = 0 := by
      intro x hx
      by_contra h
      exact hn ⟨x,hx,h⟩
    have hu (i : Fin k) : u i = 0 := hzero (u i) (u' i).property
    have hv (i : Fin k) : v i = 0 := hzero (v i) (v' i).property
    unfold Summing.poweredNumerator
    have hrpow : Real.rpow 0 p = 0 := Real.zero_rpow hp'.ne'
    have hrpow' : Real.rpow 0 (1/p) = 0 := Real.zero_rpow (by positivity : 0 < 1/p).ne'
    simp only [hu,hv,dist_self,hrpow,mul_zero,Finset.sum_const_zero,hrpow']
    exact mul_nonneg hK (Summing.ordinaryDenominator_nonneg u v a ha p hp')

/-- Exact norm identity over pointed contractions defined on entire
positive-dimensional real sup-norm spaces, including infinite norm. -/
theorem pointed_sup_norm_testing_of_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hpackages : FiberSupTestAvailable X) :
    Summing.piLExtended T p = pointedSupNormTestSup T p := by
  apply le_antisymm
  · let K := pointedSupNormTestSup T p
    change Summing.piLExtended T p ≤ K
    by_cases hK : K = ⊤
    · rw [hK]; exact le_top
    · have hK' : ENNReal.ofReal K.toReal = K := ENNReal.ofReal_toReal hK
      rw [← hK']
      apply Summing.piLExtended_le_of_admissible T p K.toReal ENNReal.toReal_nonneg
      apply admissible_of_fiber_sup_tests T p K.toReal hp ENNReal.toReal_nonneg hpackages
      intro n hn F hF hF0
      apply (Summing.piLExtended_le_iff_admissible (T ∘ F) p K.toReal (by linarith) ENNReal.toReal_nonneg).mp
      rw [hK']
      exact (le_iSup (fun H : {H : (Fin n → ℝ) → X // LipschitzWith 1 H ∧ H 0 = 0} =>
        Summing.piLExtended (T ∘ H.val) p) ⟨F,hF,hF0⟩).trans
        (le_iSup (fun n : {n : ℕ // 0 < n} =>
          ⨆ H : {H : (Fin n.val → ℝ) → X // LipschitzWith 1 H ∧ H 0 = 0},
            Summing.piLExtended (T ∘ H.val) p) ⟨n,hn⟩)
  · exact (pointedSupNormTestSup_le T p).trans (finiteSupNormTestSup_le T p (by linarith))

/-- The article's exact whole-space finite sup-norm testing theorem,
conditional only on the finite graph construction. -/
theorem finite_sup_norm_testing_of_graphs (T : X → Y) (p : ℝ) (hp : 1 ≤ p)
    (hpackages : FiberSupTestAvailable X) :
    Summing.piLExtended T p = finiteSupNormTestSup T p := by
  apply le_antisymm
  · rw [pointed_sup_norm_testing_of_graphs T p hp hpackages]
    exact pointedSupNormTestSup_le T p
  · exact finiteSupNormTestSup_le T p (by linarith)

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.graph_test_error_remove
#print axioms FarmerJohnson.CK.finiteSupNormTestSup_le
#print axioms FarmerJohnson.CK.pointedSupNormTestSup_le
#print axioms FarmerJohnson.CK.admissible_of_fiber_sup_tests
#print axioms FarmerJohnson.CK.pointed_sup_norm_testing_of_graphs
#print axioms FarmerJohnson.CK.finite_sup_norm_testing_of_graphs

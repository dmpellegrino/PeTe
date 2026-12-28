import FarmerJohnson.GeneralSumming

/-! General scalar test estimates, normalization, precomposition with
contractions, and the extended-real Lipschitz summing constant. -/
open scoped BigOperators
namespace FarmerJohnson.Summing
variable {α β γ ι : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] [Fintype ι]

theorem constant_scalar_lipschitz (r : ℝ) : LipschitzWith 1 (fun _ : α => r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_self, NNReal.coe_one, one_mul] using (dist_nonneg : 0 ≤ dist x y)

omit [Fintype ι] in
theorem normalize_lipschitz (g : α → ℝ) (hg : LipschitzWith 1 g) (o : α) :
    LipschitzWith 1 (fun x => g x-g o) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, show g x-g o-(g y-g o) = g x-g y by ring, ← Real.dist_eq]
  exact hg.dist_le_mul x y

theorem normalize_scalarValues (u v : ι → α) (w : ι → ℝ) (p : ℝ)
    (φ : ℝ → ℝ) (o : α) :
    Set.range (fun g : {g : α → ℝ // LipschitzWith 1 g ∧ g o = 0} =>
      φ (poweredScalarSum u v w p g.val)) = scalarValues u v w p φ := by
  ext r
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g.val,g.property.1⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨fun x => g.val x-g.val o, normalize_lipschitz g.val g.property o, sub_self _⟩, ?_⟩
    change φ (poweredScalarSum u v w p (fun x => g.val x-g.val o)) =
      φ (poweredScalarSum u v w p g.val)
    apply congrArg φ
    unfold poweredScalarSum
    apply Finset.sum_congr rfl
    intro i _
    rw [show g.val (u i)-g.val o-(g.val (v i)-g.val o) =
      g.val (u i)-g.val (v i) by ring]

omit [PseudoMetricSpace α] in
theorem poweredScalarSum_nonneg (u v : ι → α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (g : α → ℝ) :
    0 ≤ poweredScalarSum u v w p g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarSum_le_idNumerator (u v : ι → α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 0 ≤ p) (g : α → ℝ)
    (hg : LipschitzWith 1 g) :
    poweredScalarSum u v w p g ≤ poweredNumerator id u v w p := by
  unfold poweredScalarSum poweredNumerator
  apply Finset.sum_le_sum
  intro i _
  have h : |g (u i)-g (v i)| ≤ dist (u i) (v i) := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul (u i) (v i)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) h hp) (hw i)

theorem scalarValues_nonempty (u v : ι → α) (w : ι → ℝ) (p : ℝ) (φ : ℝ → ℝ) :
    (scalarValues u v w p φ).Nonempty :=
  ⟨_, ⟨⟨fun _ => 0, constant_scalar_lipschitz 0⟩, rfl⟩⟩

theorem scalarValues_bddAbove (u v : ι → α) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (p : ℝ) (hp : 0 ≤ p) (φ : ℝ → ℝ)
    (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b) :
    BddAbove (scalarValues u v w p φ) := by
  refine ⟨φ (poweredNumerator id u v w p), ?_⟩
  rintro _ ⟨g,rfl⟩
  exact hφ _ _ (poweredScalarSum_nonneg u v w hw p g.val)
    (scalarSum_le_idNumerator u v w hw p hp g.val g.property)

theorem scalarValues_comp_subset (S : α → β) (hS : LipschitzWith 1 S)
    (u v : ι → α) (w : ι → ℝ) (p : ℝ) (φ : ℝ → ℝ) :
    scalarValues (fun i => S (u i)) (fun i => S (v i)) w p φ ⊆
      scalarValues u v w p φ := by
  rintro _ ⟨g,rfl⟩
  have h : LipschitzWith 1 (g.val ∘ S) := by simpa only [one_mul] using g.property.comp hS
  exact ⟨⟨g.val ∘ S,h⟩,rfl⟩

theorem testAdmissible_precompose (T : β → γ) (S : α → β)
    (hS : LipschitzWith 1 S) (p C : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (φ : ℝ → ℝ) (hφ : ∀ a b, 0 ≤ a → a ≤ b → φ a ≤ φ b)
    (hT : TestAdmissible T p C φ) : TestAdmissible (T ∘ S) p C φ := by
  intro k u v w hw
  have H := hT k (fun i => S (u i)) (fun i => S (v i)) w hw
  have hsup := csSup_le_csSup (scalarValues_bddAbove u v w hw p hp φ hφ)
    (scalarValues_nonempty (fun i => S (u i)) (fun i => S (v i)) w p φ)
    (scalarValues_comp_subset S hS u v w p φ)
  exact H.trans (mul_le_mul_of_nonneg_left hsup hC)

theorem admissible_precompose (T : β → γ) (S : α → β)
    (hS : LipschitzWith 1 S) (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C)
    (hT : Admissible T p C) : Admissible (T ∘ S) p C :=
  testAdmissible_precompose T S hS p C hp.le hC _ (fun _ _ ha hab =>
    Real.rpow_le_rpow ha hab (by positivity)) hT

/-- Unlike a real infimum over an empty set, this definition returns
∞ if there is no finite admissible constant. -/
noncomputable def piLExtended (S : α → β) (p : ℝ) : ENNReal :=
  sInf (Set.range fun C : {C : ℝ // 0 ≤ C ∧ Admissible S p C} => ENNReal.ofReal C.val)

theorem piLExtended_le_of_admissible (S : α → β) (p C : ℝ)
    (hC : 0 ≤ C) (h : Admissible S p C) : piLExtended S p ≤ ENNReal.ofReal C :=
  sInf_le ⟨⟨C,hC,h⟩,rfl⟩

theorem piLExtended_precompose (T : β → γ) (S : α → β)
    (hS : LipschitzWith 1 S) (p : ℝ) (hp : 0 < p) :
    piLExtended (T ∘ S) p ≤ piLExtended T p := by
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  exact piLExtended_le_of_admissible _ _ _ C.property.1
    (admissible_precompose T S hS p C.val hp C.property.1 C.property.2)

theorem piLExtended_eq_top_of_not_summing (S : α → β) (p : ℝ)
    (h : ¬ IsLipschitzPSumming S p) : piLExtended S p = ⊤ := by
  have he : (Set.range fun C : {C : ℝ // 0 ≤ C ∧ Admissible S p C} =>
      ENNReal.ofReal C.val) = ∅ := by
    ext r
    constructor
    · rintro ⟨C,rfl⟩
      exact False.elim (h ⟨C.val,C.property⟩)
    · intro hr
      exact False.elim hr
  unfold piLExtended
  rw [he,sInf_empty]

end FarmerJohnson.Summing

#print axioms FarmerJohnson.Summing.constant_scalar_lipschitz
#print axioms FarmerJohnson.Summing.normalize_lipschitz
#print axioms FarmerJohnson.Summing.normalize_scalarValues
#print axioms FarmerJohnson.Summing.poweredScalarSum_nonneg
#print axioms FarmerJohnson.Summing.scalarSum_le_idNumerator
#print axioms FarmerJohnson.Summing.scalarValues_nonempty
#print axioms FarmerJohnson.Summing.scalarValues_bddAbove
#print axioms FarmerJohnson.Summing.scalarValues_comp_subset
#print axioms FarmerJohnson.Summing.testAdmissible_precompose
#print axioms FarmerJohnson.Summing.admissible_precompose
#print axioms FarmerJohnson.Summing.piLExtended_le_of_admissible
#print axioms FarmerJohnson.Summing.piLExtended_precompose
#print axioms FarmerJohnson.Summing.piLExtended_eq_top_of_not_summing

import RosWeightedIncidence
open Finset
namespace RosWeighted
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def injectiveTuples (k : ℕ) : Finset (Fin k → I) :=
  open Classical in univ.filter Function.Injective

def tupleImage {k : ℕ} (f : Fin k → I) : Finset I := univ.image f

theorem mem_injectiveTuples {k : ℕ} {f : Fin k → I} :
    f ∈ injectiveTuples k ↔ Function.Injective f := by
  classical
  simp [injectiveTuples]

theorem tuple_fiber_card (k : ℕ) (B : Finset I) (hB : B.card = k) :
    ((injectiveTuples k).filter fun f => tupleImage f = B).card = k.factorial := by
  classical
  let T := (injectiveTuples k : Finset (Fin k → I)).filter fun f => tupleImage f = B
  have hmem : ∀ (f : ↥T) (x : Fin k), f.val x ∈ B := by
    intro f x
    have h := (mem_filter.mp f.property).2
    rw [← h]
    exact mem_image.mpr ⟨x, mem_univ _, rfl⟩
  let g : ↥T → (Fin k ≃ ↥B) := fun f =>
    Equiv.ofBijective (fun x => ⟨f.val x, hmem f x⟩) (by
      constructor
      · intro x y h
        exact (mem_injectiveTuples.mp (mem_filter.mp f.property).1) (congrArg Subtype.val h)
      · intro b
        have he := (mem_filter.mp f.property).2
        have hb : b.val ∈ tupleImage f.val := he.symm ▸ b.property
        obtain ⟨x, _, hx⟩ := mem_image.mp hb
        exact ⟨x, Subtype.ext hx⟩)
  have hg : Function.Bijective g := by
    constructor
    · intro f f' h
      apply Subtype.ext
      funext x
      exact congrArg (fun e : Fin k ≃ ↥B => (e x).val) h
    · intro e
      let f : Fin k → I := fun x => (e x).val
      have hf : Function.Injective f := fun x y h => e.injective (Subtype.ext h)
      have hi : tupleImage f = B := by
        ext b
        constructor
        · intro hb
          obtain ⟨x, _, rfl⟩ := mem_image.mp hb
          exact (e x).property
        · intro hb
          obtain ⟨x, hx⟩ := e.surjective ⟨b, hb⟩
          exact mem_image.mpr ⟨x, mem_univ _, congrArg Subtype.val hx⟩
      refine ⟨⟨f, mem_filter.mpr ⟨mem_injectiveTuples.mpr hf, hi⟩⟩, ?_⟩
      ext x
      rfl
  have hc := Fintype.card_congr (Equiv.ofBijective g hg)
  have e : Fin k ≃ ↥B := (by simpa [hB] using B.equivFin.symm)
  rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_coe] at hc
  exact hc

/-- The usual factorial bound for elementary symmetric sums, for arbitrary
nonnegative list probabilities. -/
theorem elementaryMass_factorial (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    (k.factorial : ℝ) * elementaryMass p k ≤ (∑ i, p i)^k := by
  classical
  let T := (injectiveTuples k : Finset (Fin k → I))
  have hm : ∀ f ∈ T, tupleImage f ∈ (univ : Finset I).powersetCard k := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [tupleImage, card_image_of_injective _ (mem_injectiveTuples.mp hf), card_univ, Fintype.card_fin]⟩
  have hprod : ∀ f ∈ T, (∏ i ∈ tupleImage f, p i) = ∏ x, p (f x) := by
    intro f hf
    rw [tupleImage, prod_image]
    exact fun _ _ _ _ h => mem_injectiveTuples.mp hf h
  calc
    _ = ∑ B ∈ (univ : Finset I).powersetCard k,
        ∑ f ∈ T.filter (fun f => tupleImage f = B), ∏ i ∈ B, p i := by
      rw [elementaryMass, mul_sum]
      apply sum_congr rfl
      intro B hB
      rw [sum_const, tuple_fiber_card k B (mem_powersetCard.mp hB).2, nsmul_eq_mul]
    _ = ∑ f ∈ T, ∏ i ∈ tupleImage f, p i :=
      sum_fiberwise_of_maps_to' hm _
    _ = ∑ f ∈ T, ∏ x, p (f x) := sum_congr rfl hprod
    _ ≤ ∑ f : Fin k → I, ∏ x, p (f x) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => prod_nonneg fun x _ => hp (f x))
    _ = _ := by rw [Finset.sum_pow']; simp

#print axioms elementaryMass_factorial
end RosWeighted

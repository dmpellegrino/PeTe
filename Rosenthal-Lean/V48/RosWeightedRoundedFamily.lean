import RosWeightedSmallEvent
import RosWeightedRoundingCount
open Finset
namespace RosWeighted
noncomputable section
open Classical
variable {I X : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

def codeFamily (l : I → ℕ) (d : I → ℝ) (B : ℝ) :
    Finset ((i : I) → Fin (l i) → ℤ × ℤ) :=
  Fintype.piFinset fun i => Fintype.piFinset fun _ : Fin (l i) => roundingPairAlphabet (d i) B

def decodePair (d : ℝ) (c : ℤ × ℤ) : ℂ :=
  ⟨d*c.1,d*c.2⟩

def decodeFamily (l : I → ℕ) (d : I → ℝ) (q : (i : I) → X → Fin (l i))
    (c : (i : I) → Fin (l i) → ℤ × ℤ) : I → X → ℂ :=
  fun i x => decodePair (d i) (c i (q i x))

def admissibleSmall (b : ℝ) (v : I → X → ℂ) : Prop :=
  (∀ i x, b*‖v i x‖ ≤ 1) ∧
  (∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ)) ≤ 1

def roundedFamily (l : I → ℕ) (d : I → ℝ) (B b : ℝ) (q : (i : I) → X → Fin (l i)) :
    Finset (I → X → ℂ) :=
  ((codeFamily l d B).image (decodeFamily l d q)).filter (admissibleSmall b)

theorem codeFamily_card (l : I → ℕ) (d : I → ℝ) (B : ℝ) :
    (codeFamily l d B).card = ∏ i, (roundingPairAlphabet (d i) B).card^(l i) := by
  simp [codeFamily,Fintype.card_piFinset,prod_const]

theorem roundedFamily_card_le (l : I → ℕ) (d : I → ℝ) (B b : ℝ) (q : (i : I) → X → Fin (l i)) :
    ((roundedFamily l d B b q).card:ℝ) ≤
      ∏ i, ((roundingPairAlphabet (d i) B).card:ℝ)^(l i) := by
  have h : (roundedFamily l d B b q).card ≤ (codeFamily l d B).card :=
    (card_filter_le _ _).trans card_image_le
  rw [codeFamily_card] at h
  exact_mod_cast h

theorem roundedFamily_mem (l : I → ℕ) (d : I → ℝ) (B b : ℝ)
    (q : (i : I) → X → Fin (l i)) (w : (i : I) → Fin (l i) → ℂ)
    (hd : ∀ i, 0 < d i) (hw : ∀ i x, ‖w i x‖ ≤ B)
    (ha : admissibleSmall b (fun i x => roundComplex (d i) (w i (q i x)))) :
    (fun i x => roundComplex (d i) (w i (q i x))) ∈ roundedFamily l d B b q := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨fun i x => (roundingCode (d i) (w i x).re,roundingCode (d i) (w i x).im),?_,?_⟩,ha⟩
  · simp only [codeFamily,Fintype.mem_piFinset]
    exact fun i x => roundingPair_mem (d i) B (hd i) (w i x) (hw i x)
  · rfl

theorem roundedFamily_union (l : I → ℕ) (d : I → ℝ) (B b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (q : (i : I) → X → Fin (l i)) (h : ℕ) :
    RosUnion.mass ((roundedFamily l d B b q).biUnion fun v => smallManyRows v t h) ≤
      (∏ i, ((roundingPairAlphabet (d i) B).card:ℝ)^(l i)) *
        ((Nat.choose (Fintype.card X) h:ℝ)*(4:ℝ)^h*Real.exp (h*b^2-h*(b*t))) := by
  refine (RosUnion.union_bound _ _ _ ?_).trans (mul_le_mul_of_nonneg_right
    (roundedFamily_card_le l d B b q) (by positivity))
  intro v hv
  have ha := (mem_filter.mp hv).2
  exact smallManyRows_mass v b t hb ht ha.1 ha.2 h

#print axioms roundedFamily_mem
#print axioms roundedFamily_union
end
end RosWeighted

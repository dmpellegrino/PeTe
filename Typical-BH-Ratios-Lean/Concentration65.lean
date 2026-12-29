import Lemma64

namespace TypicalBH
open MeasureTheory

theorem concentration65 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {s ε δ : ℝ} (hs : 0 < s) (he : 0 < ε)
    (hl : μ.real {a | f a ≤ (1-min (ε/2) (1/2))*s} ≤ δ/2)
    (hu : μ.real {a | (1+ε/2)*s < f a} ≤ δ/2) :
    μ.real {a | ε ≤ |f a / s - 1|} ≤ δ := by
  have sub : {a | ε ≤ |f a / s - 1|} ⊆
      {a | f a ≤ (1-min (ε/2) (1/2))*s} ∪ {a | (1+ε/2)*s < f a} := by
    intro a ha
    change ε ≤ |f a / s - 1| at ha
    rcases le_abs.mp ha with h | h
    · exact Or.inr ((lt_div_iff₀ hs).mp (by linarith : 1+ε/2 < f a / s))
    · exact Or.inl ((div_le_iff₀ hs).mp (by linarith [min_le_left (ε/2) (1/2)] :
        f a / s ≤ 1-min (ε/2) (1/2)))
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hl hu).trans_eq (by ring)))

#print axioms concentration65
end TypicalBH

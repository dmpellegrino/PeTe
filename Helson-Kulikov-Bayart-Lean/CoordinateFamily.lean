import CrossCut
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace

structure CutData (p : ℝ) where
  S : Set ℂ
  T : Set ℂ
  hs : MeasurableSet S
  ht : MeasurableSet T
  sep : Disjoint S T
  B : Lp ℂ 2 (bergman p)
  ρ : ℝ
  hr : 0 ≤ ρ
  d : ℝ
  hd : d = 0 ∨ d = 1

namespace CutData
variable {n : ℕ} {p : ℝ} (q : CutData p)

def keep := q.S ∪ {z | z ∈ q.T ∧ q.d = 1}

theorem measurable : MeasurableSet q.keep := by
  rcases q.hd with h|h
  · simpa [keep,h] using q.hs
  · simpa [keep,h] using q.hs.union q.ht

def op (hp : 1 < p) (i : Fin (n+1)) :=
  let e := cutMap q.ht q.B
  regOp (coordCut i q.hs) (coordCut i q.ht) (coordSlice hp i e) (‖e‖^2) q.ρ q.d

theorem mask_eq (i : Fin (n+1)) :
    coordCut (p := p) i q.measurable = coordCut i q.hs + q.d • coordCut i q.ht := by
  apply ContinuousLinearMap.ext
  intro f
  change coordCut i q.measurable f = coordCut i q.hs f + q.d • coordCut i q.ht f
  apply Lp.ext
  unfold coordCut
  filter_upwards [mask_ae (q.measurable.preimage (measurable_pi_apply i)) f,
    mask_ae (q.hs.preimage (measurable_pi_apply i)) f,
    mask_ae (q.ht.preimage (measurable_pi_apply i)) f,
    Lp.coeFn_add (coordCut i q.hs f) (q.d • coordCut i q.ht f),
    Lp.coeFn_smul q.d (coordCut i q.ht f)] with y a b c e g
  unfold coordCut at e g
  rw [a,e,Pi.add_apply,g,Pi.smul_apply,b,c]
  classical
  have eval (V : Set ℂ) :
      ((fun w : Fin (n+1) → ℂ => w i) ⁻¹' V).indicator (⇑f) y =
        if y i ∈ V then f y else 0 := by
    by_cases h : y i ∈ V
    · rw [if_pos h]
      exact Set.indicator_of_mem (show y ∈ (fun w : Fin (n+1) → ℂ => w i) ⁻¹' V from h) _
    · rw [if_neg h]
      exact Set.indicator_of_not_mem (show y ∉ (fun w : Fin (n+1) → ℂ => w i) ⁻¹' V from h) _
  rw [eval,eval,eval]
  have hk : y i ∈ q.keep ↔ y i ∈ q.S ∨ (y i ∈ q.T ∧ q.d = 1) := Iff.rfl
  by_cases h : y i ∈ q.S
  · have t := Set.disjoint_left.mp q.sep h
    rw [if_pos (hk.mpr (.inl h)),if_pos h,if_neg t,smul_zero,add_zero]
  · rw [if_neg h,zero_add]
    rcases q.hd with hd|hd
    · have hn : y i ∉ q.keep := by rw [hk]; simp [h,hd]
      rw [if_neg hn,hd,zero_smul]
    · have he : y i ∈ q.keep ↔ y i ∈ q.T := by rw [hk]; simp [h,hd]
      simp only [he,hd,one_smul]

theorem ordered (hp : 1 < p) (i : Fin (n+1)) :
    OrderedStep (q.op hp i) (coordCut i q.measurable) := by
  rw [q.mask_eq]
  exact coordinate_order hp i q.hs q.ht q.sep q.B q.hr q.hd

theorem mixed (hp : 1 < p) (r : CutData p) {i j : Fin (n+1)} (h : i ≠ j) :
    Commute (coordCut i q.measurable) (r.op hp j) :=
  cross_cut hp h q.measurable r.hs r.ht _ _ _ _

end CutData
#print axioms CutData.ordered
end Helson

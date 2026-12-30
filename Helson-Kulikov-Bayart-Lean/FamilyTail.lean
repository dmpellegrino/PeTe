import CoordinateFamily
noncomputable section
namespace Helson
open MeasureTheory
open scoped RealInnerProductSpace
variable {n : ℕ} {p s d : ℝ}

theorem family_tail (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    (q : Fin (n+1) → CutData p) (G : DiskHilbert (n+1) p)
    (hpp : ∀ i j, i ≠ j → Commute ((q i).op hp i) ((q j).op hp j))
    (he : ∀ i j, i ≠ j → ∀ y : DiskHilbert (n+1) p,
      coordEnergy p s j ((q i).op hp i y) ≤ coordEnergy p s j y)
    (hu : ∀ i, ∃ u : DiskHilbert n p, ‖u‖ ≤ 1 ∧
      (q i).ρ = ‖coordCut i (q i).ht (G - coordSlice hp i (q i).B u)‖^2) :
    spinEnergy p s G ≤ (1+d)*((∫ y in {y : Fin (n+1) → ℂ | ∀ i, y i ∈ (q i).keep}ᶜ,
        ‖G y‖^2 ∂bergmanLaw (n+1) p) +
      ((List.finRange (n+1)).map fun i => 2*(q i).d*(q i).ρ).sum) +
      (1+d⁻¹)*∑ j, coordEnergy p s j ((q j).op hp j G) := by
  let P := fun i => (q i).op hp i
  let B := fun i => coordCut (p := p) i (q i).measurable
  have ht := bergman_tail hp hs hd P B (fun i => (q i).ordered hp i) hpp
    (fun i j _ => mask_comm _ _) (fun i j h => (q i).mixed hp (q j) h) he G
  let U := fun i => {y : Fin (n+1) → ℂ | y i ∈ (q i).keep}
  have m (i) : MeasurableSet (U i) := (q i).measurable.preimage (measurable_pi_apply i)
  have hm : ⟪G,G-chain B (List.finRange (n+1)) G⟫ =
      ∫ y in (accepted U (List.finRange (n+1)))ᶜ, ‖G y‖^2 ∂bergmanLaw (n+1) p :=
    rejected_mass U m _ G
  have ha : accepted U (List.finRange (n+1)) =
      {y : Fin (n+1) → ℂ | ∀ i, y i ∈ (q i).keep} := by ext; simp [accepted,U]
  rw [hm,ha] at ht
  have err (i) : ⟪G,(B i-P i) G⟫ ≤ 2*(q i).d*(q i).ρ := by
    obtain ⟨u,hv,hr⟩ := hu i
    let Z := G - coordSlice hp i (q i).B u
    have h := coordinate_regular hp i (q i).hs (q i).ht (q i).sep (q i).hd
      (q i).B u hv G Z (by unfold Z; abel)
    have k := h.2.2.2.1
    change (q i).ρ = ‖coordCut i (q i).ht Z‖^2 at hr
    rw [← hr] at k
    rw [ContinuousLinearMap.sub_apply,show B i = _ from (q i).mask_eq i]
    exact k
  have hsum (l : List (Fin (n+1))) :
      (l.map fun i => ⟪G,(B i-P i) G⟫).sum ≤ (l.map fun i => 2*(q i).d*(q i).ρ).sum := by
    induction l with
    | nil => exact le_rfl
    | cons i l ih => simpa only [List.map_cons,List.sum_cons] using add_le_add (err i) ih
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hsum _))
    (by positivity)) le_rfl)

#print axioms family_tail
end Helson

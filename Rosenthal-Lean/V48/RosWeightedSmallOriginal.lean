import RosWeightedSmallTransfer
open Finset
namespace RosWeighted
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem small_original_count (J : Finset ℕ) (l : ℕ → ℕ)
    (q : (i : ↥J) → X → Fin (l i.val)) (w : (i : ↥J) → Fin (l i.val) → ℂ)
    (R : ℕ) (hR : 0 < R) (p A gamma : ℝ) (ω : PhaseSpace ↥J X)
    (hmass : (∑ i : ↥J, (∑ x, ‖w i (q i x)‖^2)/(Fintype.card X:ℝ)) ≤ 1)
    (hgood : ∀ v ∈ paddedRounded J l q R gamma,
      (exceptionalRows v ω (A*(R:ℝ)^(1-gamma))).card < smallCut (Fintype.card X) R p) :
    (((univ.filter (fun s : X => (2*A+5)*(R:ℝ)^(1-gamma) <
      ‖phaseRow (fun i x => clipped ((R:ℝ)^(-gamma)) (w i (q i x))) ω s‖)).card:ℝ) /
      Fintype.card X) ≤ (R:ℝ)^(1-p) := by
  classical
  let B := (R:ℝ)^(-gamma)
  let b := (R:ℝ)^gamma
  let d := fun i : ↥J => paddedMesh R B i.val
  let v := fun i x => roundComplex (d i) (clipped B (w i (q i x)))
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  have hB : 0 < B := Real.rpow_pos_of_pos hr _
  have hb : 0 < b := Real.rpow_pos_of_pos hr _
  have hBb : b*B = 1 := by
    dsimp [b,B]
    rw [← Real.rpow_add hr, add_neg_cancel,Real.rpow_zero]
  have hv : v ∈ paddedRounded J l q R gamma :=
    rounded_mem_of_mass _ d B b q w (fun i => paddedMesh_pos R B hr hB i.val) hB.le hb.le hBb.le hmass
  have hcount := hgood v hv
  let E := univ.filter (fun s : X => (2*A+5)*(R:ℝ)^(1-gamma) <
      ‖phaseRow (fun i x => clipped B (w i (q i x))) ω s‖)
  have hsubset : E ⊆ exceptionalRows v ω (A*(R:ℝ)^(1-gamma)) := by
    intro s hs
    have hh := (mem_filter.mp hs).2
    have he := rounded_row_error J R hR B hB (fun i x => w i (q i x)) ω s
    have ht := norm_sub_le (phaseRow (fun i x => clipped B (w i (q i x))) ω s - phaseRow v ω s) (-phaseRow v ω s)
    have ht' : ‖phaseRow (fun i x => clipped B (w i (q i x))) ω s‖ ≤
      ‖phaseRow (fun i x => clipped B (w i (q i x))) ω s - phaseRow v ω s‖ + ‖phaseRow v ω s‖ := by
      simpa only [sub_neg_eq_add,sub_add_cancel,norm_neg] using ht
    have hBR : B*(R:ℝ) = (R:ℝ)^(1-gamma) := by
      dsimp [B]
      rw [← Real.rpow_add_one hr.ne']
      congr 1; ring
    change ‖phaseRow (fun i x => clipped B (w i (q i x))) ω s - phaseRow v ω s‖ ≤ 5*B*R at he
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [show 5*B*(R:ℝ) = 5*(R:ℝ)^(1-gamma) by rw [mul_assoc,hBR]] at he
    linarith
  have hc : E.card < smallCut (Fintype.card X) R p := (card_le_card hsubset).trans_lt hcount
  have hc' : (E.card:ℝ) < (Fintype.card X:ℝ)*(R:ℝ)^(1-p) := Nat.lt_ceil.mp hc
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hX).mpr
  linarith

theorem small_original_good_of_not_risk (J : Finset ℕ) (l : ℕ → ℕ)
    (q : (i : ↥J) → X → Fin (l i.val)) (w : (i : ↥J) → Fin (l i.val) → ℂ)
    (R : ℕ) (hR : 0 < R) (p A gamma : ℝ) (ω : PhaseSpace ↥J X)
    (hmass : (∑ i : ↥J, (∑ x, ‖w i (q i x)‖^2)/(Fintype.card X:ℝ)) ≤ 1)
    (hgood : ω ∉ smallRisk (paddedRounded J l q R gamma) R p A gamma) :
    (((univ.filter (fun s : X => (2*A+5)*(R:ℝ)^(1-gamma) <
      ‖phaseRow (fun i x => clipped ((R:ℝ)^(-gamma)) (w i (q i x))) ω s‖)).card:ℝ) /
      Fintype.card X) ≤ (R:ℝ)^(1-p) := by
  apply small_original_count J l q w R hR p A gamma ω hmass
  intro v hv
  by_contra! h
  exact hgood (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

#print axioms small_original_count
#print axioms small_original_good_of_not_risk
end
end RosWeighted

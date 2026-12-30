import OrderedRegular
noncomputable section
namespace Helson
open scoped RealInnerProductSpace
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem chain_energy (P : ι → H →L[ℝ] H) (j : ι) (E : H → ℝ)
    (hp : ∀ i, i ≠ j → Commute (P i) (P j))
    (he : ∀ i, i ≠ j → ∀ y, E (P i y) ≤ E y) (l : List ι) (hl : l.Nodup)
    (hj : j ∈ l) (x : H) : E (chain P l x) ≤ E (P j x) := by
  have aux (s : List ι) (hn : j ∉ s) (y : H) : E (chain P s y) ≤ E y := by
    induction s with
    | nil => exact le_rfl
    | cons i s ih =>
      simp only [List.mem_cons,not_or] at hn
      exact (he i (Ne.symm hn.1) (chain P s y)).trans (ih hn.2)
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    change E (P i (chain P l x)) ≤ _
    rcases List.mem_cons.mp hj with hji|h
    · subst i
      have h := chain_comm (P := P) (A := P j) l (fun k hk =>
        (hp k (by rintro rfl; exact hi hk)).symm)
      have e : P j (chain P l x) = chain P l (P j x) := DFunLike.congr_fun h.eq x
      rw [e]
      exact aux l hi _
    · exact (he i (by rintro rfl; exact hi h) _).trans (ih hl h)

theorem joint_tail [Fintype ι] (P B : ι → H →L[ℝ] H)
    (ho : ∀ i, OrderedStep (P i) (B i))
    (hpp : ∀ i j, i ≠ j → Commute (P i) (P j))
    (hbb : ∀ i j, i ≠ j → Commute (B i) (B j))
    (hbp : ∀ i j, i ≠ j → Commute (B i) (P j))
    (E : ι → H → ℝ) (he : ∀ i j, i ≠ j → ∀ y, E j (P i y) ≤ E j y)
    (l : List ι) (hl : l.Nodup) (hall : ∀ j, j ∈ l)
    (x : H) {d J : ℝ} (hd : 0 < d)
    (hs : J ≤ (1+d)*‖x-chain P l x‖^2 + (1+d⁻¹)*∑ j, E j (chain P l x)) :
    J ≤ (1+d)*(⟪x,x-chain B l x⟫ + (l.map fun i => ⟪x,(B i-P i) x⟫).sum) +
        (1+d⁻¹)*∑ j, E j (P j x) := by
  refine hs.trans (add_le_add (mul_le_mul_of_nonneg_left
    (joint_loss P B ho hpp hbb hbp l hl x) (by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)))
  intro j _
  exact chain_energy P j (E j) (fun i => hpp i j) (fun i => he i j) l hl (hall j) x

#print axioms joint_tail
end Helson

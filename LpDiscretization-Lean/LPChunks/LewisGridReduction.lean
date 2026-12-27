import LPChunks.LewisSplit
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators RealInnerProductSpace
namespace PTLewis
open Finset Classical
noncomputable section
local instance (priority := low) (P : Prop) : Decidable P := Classical.propDecidable P
universe u v z
set_option maxHeartbeats 1500000

/-- Exact common normalization for each weighted family of copies. -/
theorem normalized_copies_weighted {I : Type v} [Fintype I]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : I → E) (k : I → ℕ) (p B : ℝ)
    (w : (i : I) → Fin (k i) → ℝ)
    (hp : 0 < p) (hB : 0 < B) (hk : ∀ i, 0 < k i) (y : E) :
    (∑ i, ∑ j, w i j * |⟪normalizedCopies b k p B i,y⟫|^p) =
      B⁻¹ * (∑ i, ((∑ j, w i j)/(k i : ℝ))*|⟪b i,y⟫|^p) := by
  rw [← split_weighted_family p (fun i => ⟪b i,y⟫) k w hp hk]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [normalizedCopies,real_inner_smul_left,real_inner_smul_left,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hB.le _),Real.mul_rpow (by positivity) (abs_nonneg _),
    ← Real.rpow_mul hB.le,div_mul_cancel₀ _ hp.ne',Real.rpow_neg_one]
  ring

#print axioms normalized_copies_weighted

theorem normalized_copies_discrepancy {I : Type v} [Fintype I]
    {E : Type z} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : I → E) (k : I → ℕ) (p B : ℝ)
    (w : (i : I) → Fin (k i) → ℝ)
    (hp : 0 < p) (hB : 0 < B) (hk : ∀ i, 0 < k i) (y : E) :
    (∑ i, ∑ j, (w i j-1)*|⟪normalizedCopies b k p B i,y⟫|^p) =
      B⁻¹ * (∑ i, (((∑ j, w i j)/(k i : ℝ))-1)*|⟪b i,y⟫|^p) := by
  simp_rw [sub_mul,one_mul,Finset.sum_sub_distrib]
  rw [normalized_copies_weighted b k p B w hp hB hk y,
      normalized_copies_moment b k p B hp hB hk y, mul_sub]

#print axioms normalized_copies_discrepancy

/-- Reindex the actual grid theorem on the dependent finite family of copies,
then collapse them to the original labels. H is exactly the unconditional
Euclidean relative estimate kernel-checked in run 543; it is discharged
in the final composition, not a new hypothesis of Proposition 2.1. -/
theorem proposition_2_1_param
    (H : ∀ (p sigma : ℝ), 2 < p → 0 < sigma →
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (M d : ℕ) (C : Type u) [Fintype C]
          (x : Fin M → EuclideanSpace ℝ (Fin d)) (cost : C → Fin M → ℝ)
          (W : ℝ), 0 < M → 1 ≤ W →
          (∀ i, ‖x i‖ ≤ 1) → (Fintype.card C : ℝ) ≤ (M:ℝ)/128 →
          (∀ y : EuclideanSpace ℝ (Fin d), (∑ i, |⟪x i,y⟫|^p) ≤ W → ‖y‖ ≤ 1) →
          ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
            4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
            (∀ j, (∑ i, w i*cost j i) = ∑ i, cost j i) ∧
            ∀ y : EuclideanSpace ℝ (Fin d), |∑ i, (w i-1)*|⟪x i,y⟫|^p| ≤
              K*W^(-(1/(2+sigma)))*(∑ i, |⟪x i,y⟫|^p))
    (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (I : Type v) [Fintype I] (V : Type z) [AddCommGroup V] [Module ℝ V]
        [FiniteDimensional ℝ V] (C : Type u) [Fintype C]
        (a : I → V →ₗ[ℝ] ℝ) (cost : C → I → ℝ),
        0 < rowRank a → 0 < Fintype.card I →
        128*(Fintype.card C : ℝ) ≤ (Fintype.card I : ℝ) →
        1 ≤ (Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)) →
        ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧
          32*(univ.filter (fun i => q i ≠ 0)).card ≤ 27*Fintype.card I ∧
          (∀ j, (∑ i, q i*cost j i) = ∑ i, cost j i) ∧
          ∀ x : V, |∑ i, (q i-1)*|a i x|^p| ≤
            K*((Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2)))^(-(1/(2+sigma)))*
              (∑ i, |a i x|^p) := by
  classical
  obtain ⟨K,hK,hgrid⟩ := H p sigma hp hs
  refine ⟨K,hK,?_⟩
  intro I _ V _ _ _ C _ a cost hr hn hc hW
  let W : ℝ := (Fintype.card I : ℝ)/(8*(rowRank a : ℝ)^(p/2))
  have hp0 : 0 < p := by linarith only [hp]
  obtain ⟨b,k,B,hB,hk,hlo,hhi,hrep,hsmall,hball⟩ :=
    lewis_split_normalization a p hp hr hn
  let S := Σ i : I, Fin (k i)
  let M := Fintype.card S
  let e : Fin M ≃ S := (Fintype.equivFin S).symm
  have hM_eq : (M : ℝ) = ∑ i, (k i : ℝ) := by
    simp [M,S,Fintype.card_sigma,Nat.cast_sum]
  have hlo' : (Fintype.card I : ℝ) ≤ (M : ℝ) := hM_eq.symm ▸ hlo
  have hhi' : (M : ℝ) ≤ 9*(Fintype.card I : ℝ)/8 := hM_eq.symm ▸ hhi
  have hM : 0 < M := by
    have hN : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr hn
    exact_mod_cast hN.trans_le hlo'
  have hcM : (Fintype.card C : ℝ) ≤ (M : ℝ)/128 := by
    linarith only [hc,hlo']
  let xx : Fin M → EuclideanSpace ℝ (Fin (rowRank a)) :=
    fun j => normalizedCopies b k p B (e j).1
  let cc : C → Fin M → ℝ := fun t j => cost t (e j).1/(k (e j).1 : ℝ)
  have hnorm (y : EuclideanSpace ℝ (Fin (rowRank a))) :
      (∑ j, |⟪xx j,y⟫|^p) =
        ∑ i, ∑ _j : Fin (k i), |⟪normalizedCopies b k p B i,y⟫|^p := by
    calc
      _ = ∑ s : S, |⟪normalizedCopies b k p B s.1,y⟫|^p :=
        e.sum_comp (fun s : S => |⟪normalizedCopies b k p B s.1,y⟫|^p)
      _ = _ := Fintype.sum_sigma _
  obtain ⟨w,hw,hcard,hcost,hd⟩ :=
    hgrid M (rowRank a) C xx cc W hM hW (fun j => hsmall (e j).1) hcM
      (fun y hy => hball y ((hnorm y).symm ▸ hy))
  let ww : (i : I) → Fin (k i) → ℝ := fun i j => w (e.symm ⟨i,j⟩)
  let q : I → ℝ := fun i => (∑ j, ww i j)/(k i : ℝ)
  have hcard_eq :
      (univ.filter (fun s : S => w (e.symm s) ≠ 0)).card =
        (univ.filter (fun j : Fin M => w j ≠ 0)).card := by
    have h := Fintype.card_congr (e.symm.subtypeEquiv
      (p := fun s : S => w (e.symm s) ≠ 0)
      (q := fun j : Fin M => w j ≠ 0) (fun _ => Iff.rfl))
    simpa only [Fintype.card_subtype] using h
  have hsub := split_collapsed_support k ww
  change (univ.filter (fun i => q i ≠ 0)).card ≤
    (univ.filter (fun s : S => w (e.symm s) ≠ 0)).card at hsub
  rw [hcard_eq] at hsub
  have hM8 : 8*M ≤ 9*Fintype.card I := by
    exact_mod_cast (show 8*(M : ℝ) ≤ 9*(Fintype.card I : ℝ) by linarith only [hhi'])
  refine ⟨q,fun i => split_weighted_nonneg (k i) (ww i) (fun j => (hw _).1),?_,?_,?_⟩
  · omega
  · intro t
    have hs1 : (∑ j : Fin M, w j*cc t j) =
        ∑ s : S, w (e.symm s)*(cost t s.1/(k s.1 : ℝ)) := by
      simpa only [e.symm_apply_apply,cc] using
        e.sum_comp (fun s : S => w (e.symm s)*(cost t s.1/(k s.1 : ℝ)))
    have hs2 : (∑ j : Fin M, cc t j) = ∑ i, cost t i := by
      calc
        _ = ∑ s : S, cost t s.1/(k s.1 : ℝ) :=
          e.sum_comp (fun s : S => cost t s.1/(k s.1 : ℝ))
        _ = ∑ i, ∑ _j : Fin (k i), cost t i/(k i : ℝ) := Fintype.sum_sigma _
        _ = _ := Finset.sum_congr rfl (fun i _ => split_cost_sum (cost t i) (k i) (hk i))
    have h := hcost t
    rw [hs1,hs2,Fintype.sum_sigma] at h
    change (∑ i, ∑ j, ww i j*(cost t i/(k i : ℝ))) = ∑ i, cost t i at h
    rw [split_weighted_cost_family k ww (fun i t => cost t i) t] at h
    exact h
  · intro x
    obtain ⟨y,hy⟩ := hrep x
    have hs1 : (∑ j : Fin M, (w j-1)*|⟪xx j,y⟫|^p) =
        ∑ s : S, (w (e.symm s)-1)*|⟪normalizedCopies b k p B s.1,y⟫|^p := by
      simpa only [e.symm_apply_apply,xx] using
        e.sum_comp (fun s : S => (w (e.symm s)-1)*|⟪normalizedCopies b k p B s.1,y⟫|^p)
    have h := hd y
    rw [hs1,Fintype.sum_sigma,hnorm] at h
    change |∑ i, ∑ j, (ww i j-1)*|⟪normalizedCopies b k p B i,y⟫|^p| ≤
      K*W^(-(1/(2+sigma)))*(∑ i, ∑ _j : Fin (k i), |⟪normalizedCopies b k p B i,y⟫|^p) at h
    rw [normalized_copies_discrepancy b k p B ww hp0 hB hk y,
      normalized_copies_moment b k p B hp0 hB hk y,
      abs_mul,abs_of_pos (inv_pos.mpr hB)] at h
    have h' : |∑ i, (q i-1)*|⟪b i,y⟫|^p| ≤
        K*W^(-(1/(2+sigma)))*(∑ i, |⟪b i,y⟫|^p) := by
      apply le_of_mul_le_mul_left _ (inv_pos.mpr hB)
      rw [mul_left_comm B⁻¹ (K*W^(-(1/(2+sigma))))]
      exact h
    simpa only [← hy] using h'

#print axioms proposition_2_1_param

end
end PTLewis


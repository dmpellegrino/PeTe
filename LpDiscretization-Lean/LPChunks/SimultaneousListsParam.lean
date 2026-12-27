import LPChunks.LocalizedScalesParam
import LPChunks.Graphs

namespace PTHeight
open scoped BigOperators RealInnerProductSpace
variable {M d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- One common output set for a finite collection of heights and
resolutions. No choice of records is repeated for an adjacent pair. -/
theorem simultaneous_localized_lists_param {V : Type*} [Fintype V]
    (H : AnalyticStageContract M d)
    (x : Fin M → E) (a p R : ℝ) (u ω h : V → ℝ)
    (hM : 0 < M) (ha : 0 < a) (hp : 2 ≤ p) (hR : 1 ≤ R)
    (hu : ∀ b, 0 < u b) (hu1 : ∀ b, u b ≤ 1)
    (hw : ∀ b, 0 < ω b) (hw1 : ∀ b, ω b ≤ 1/2)
    (hx : ∀ i, ‖x i‖ ≤ 1) (_hh : ∀ b, 0 < h b)
    (herr : ∀ b, (5*(⌈1/a⌉₊:ℝ)+1)*u b ≤ (h b/2^(⌈1/a⌉₊+1))/2) :
    let n := ⌈1/a⌉₊
    let J := fun b => ⌈2*(u b)^(-a)⌉₊
    let s := fun b => layerRadius a (u b)
    let q := fun b (t : ℕ) => (16*(J b:ℝ))^t*p
    let Z := fun b => layerMoment (J b) a (u b) (ω b) R
    ∃ (S : Finset (Fin M)) (L : V → ℕ → ColumnLayer M),
      (1-(n:ℝ)*(∑ b, ω b))*(M:ℝ) ≤ (S.card:ℝ) ∧
      (∀ b t, t < n → S ⊆ (L b t).labels ∧ (L b t).Valid (u b)
        (1+(stageBudget (J b) (ω b) (u b) (s b t) (Z b t)/(u b)^2)^(8*q b t*(J b:ℝ)))) ∧
      ∀ y : E, ‖y‖ ≤ 1 → (∑ i, |⟪x i,y⟫|^p) ≤ R^p →
        ∃ c : V → ℕ → ColumnList M,
          (∀ b t, t < n → (c b t).Valid (L b t) ((s b t)^2/(u b)^2)) ∧
          ∀ b j, j ∈ S →
            |⟪x j,y⟫-(∑ t ∈ Finset.range n, (c b t).eval (L b t) j)| ≤
              (h b/2^(n+1))/2 := by
  classical
  intro n J s q Z
  choose I L hI using fun b => localized_lists_param H x a p R (u b) (ω b)
    hM ha hp hR (hu b) (hu1 b) (hw b) (hw1 b) hx
  let U := fun b => Finset.univ \ I b
  let T := Finset.univ.biUnion U
  let S := Finset.univ \ T
  have hsub (b) : S ⊆ I b := by
    intro i hi
    by_contra hn
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_biUnion.mpr
      ⟨b,Finset.mem_univ b,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hn⟩⟩)
  refine ⟨S,L,?_,?_,?_⟩
  · have hcard (A : Finset (Fin M)) :
        ((Finset.univ \ A).card:ℝ) + (A.card:ℝ) = M := by
      exact_mod_cast (show (Finset.univ \ A).card + A.card = M by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)]
        simp)
    have hbound (b) : ((U b).card:ℝ) ≤ (n:ℝ)*ω b*M := by
      have hi : (1-(n:ℝ)*ω b)*(M:ℝ) ≤ ((I b).card:ℝ) := (hI b).1
      unfold U
      linarith [hcard (I b)]
    have ht : (T.card:ℝ) ≤ (n:ℝ)*(∑ b, ω b)*M := by
      have hc : T.card ≤ ∑ b, (U b).card :=
        PTGraphs.layer_union_card Finset.univ U _ (fun _ _ => le_rfl)
      have hc' := (Nat.cast_le (α := ℝ)).mpr hc
      rw [Nat.cast_sum] at hc'
      rw [Finset.mul_sum,Finset.sum_mul]
      exact hc'.trans (Finset.sum_le_sum (fun b _ => hbound b))
    unfold S
    linarith [hcard T]
  · intro b t ht
    exact ⟨(hsub b).trans ((hI b).2.1 t ht).1,((hI b).2.1 t ht).2⟩
  intro y hy hy'
  choose c hc using fun b => (hI b).2.2 y hy hy'
  refine ⟨c,fun b t ht => (hc b).1 t ht,?_⟩
  intro b j hj
  exact ((hc b).2 j (hsub b hj)).trans (herr b)

#print axioms simultaneous_localized_lists_param
end PTHeight



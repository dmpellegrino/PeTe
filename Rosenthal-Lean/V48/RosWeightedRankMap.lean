import RosWeightedEnvelopeBound
open Finset
namespace RosWeighted
noncomputable section

/-- Order statistics commute with nonnegative monotone transforms
vanishing at zero (including truncation and positive powers). -/
theorem rankValue_map {I : Type} [Fintype I] [DecidableEq I] (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (f : ℝ → ℝ) (hf : Monotone f) (hf0 : f 0 = 0)
    (r : ℕ) (hr : 0 < r) :
    rankValue (fun i => f (v i)) r = f (rankValue v r) := by
  classical
  let x := rankValue v r
  let y := rankValue (fun i => f (v i)) r
  have hx : 0 ≤ x := rankValue_nonneg _ _
  have hy : 0 ≤ y := rankValue_nonneg _ _
  have hfx : 0 ≤ f x := hf0 ▸ hf hx
  change y = f x
  apply le_antisymm
  · by_cases hy0 : y = 0
    · rw [hy0]; exact hfx
    · have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      let S := univ.filter fun i => y ≤ f (v i)
      have hc : r ≤ S.card := rankValue_hit _ r y hyp le_rfl
      have hS : S.Nonempty := card_pos.mp (hr.trans_le hc)
      let T := S.image v
      have hT : T.Nonempty := hS.image _
      let t := T.min' hT
      obtain ⟨i,hi,hit⟩ := mem_image.mp (min'_mem T hT)
      change v i = t at hit
      have ht : 0 ≤ t := by rw [← hit]; exact hv i
      have hyt : y ≤ f t := by rw [← hit]; exact (mem_filter.mp hi).2
      have hsub : S ⊆ univ.filter fun j => t ≤ v j := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _,min'_le T _ (mem_image.mpr ⟨j,hj,rfl⟩)⟩
      have htx : t ≤ x := rankValue_ge_of_hit v r hr t (hc.trans (card_le_card hsub))
      exact hyt.trans (hf htx)
  · by_cases hx0 : x = 0
    · rw [hx0,hf0]; exact hy
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hc := rankValue_hit v r x hxp le_rfl
      have hsub : (univ.filter fun i => x ≤ v i) ⊆ univ.filter fun i => f x ≤ f (v i) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,hf (mem_filter.mp hi).2⟩
      exact rankValue_ge_of_hit _ r hr _ (hc.trans (card_le_card hsub))

theorem rankValue_trunc_power {I : Type} [Fintype I] [DecidableEq I] (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (p a : ℝ) (hp : 0 < p) (ha : 0 < a) (r : ℕ) (hr : 0 < r) :
    (rankValue (fun i => if a ≤ v i then (v i)^p else 0) r)^(1/p) =
      if a ≤ rankValue v r then rankValue v r else 0 := by
  let f : ℝ → ℝ := fun x => if a ≤ x then x^p else 0
  have hf : Monotone f := by
    intro x y hxy
    by_cases hx : a ≤ x
    · have hy := hx.trans hxy
      simpa [f,hx,hy] using Real.rpow_le_rpow (ha.le.trans hx) hxy hp.le
    · by_cases hy : a ≤ y
      · simpa [f,hx,hy] using Real.rpow_nonneg (ha.le.trans hy) p
      · simp [f,hx,hy]
  have hf0 : f 0 = 0 := by simp [f,not_le.mpr ha]
  change (rankValue (fun i => f (v i)) r)^(1/p) = _
  rw [rankValue_map v hv f hf hf0 r hr]
  dsimp [f]
  split
  · rw [← Real.rpow_mul (rankValue_nonneg _ _),show p*(1/p)=1 by field_simp,Real.rpow_one]
  · exact Real.zero_rpow (by positivity : (1/p:ℝ) ≠ 0)

theorem rankEnvelope_eq {M J : ℕ} {l : Fin J → ℕ} (p γ : ℝ) (hp : 0 < p)
    (q : (j : Fin J) → Fin M → Fin (l j))
    (g : (j : Fin J) → Fin (l j) → ℝ) (hg : ∀ j x, 0 ≤ g j x)
    (a : ℕ) (s : Fin M) :
    rankEnvelope p γ q g a s =
      if ((2:ℝ)^a)^(-γ) ≤ rankValue (fun j => g j (q j s)) (2^a) then
        rankValue (fun j => g j (q j s)) (2^a) else 0 :=
  rankValue_trunc_power _ (fun j => hg j _) p _ hp (by positivity) _ (by positivity)

#print axioms rankEnvelope_eq
end
end RosWeighted
